"""Deterministic QPTL replay for an ordered operator equation or an unequal entry."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

# These are the possible entries of one H/X/Z word, or a product of two
# such entries. No text from a saved report is used as Lean input.
ENTRIES = {
    (0, 0): ("0", "0"),
    (1, 0): ("1", "1"),
    (-1, 0): ("-1", "-1"),
    (1, 1): ("(1/2^1)*sqrt(2)", "hadamardEntry"),
    (-1, 1): ("(-1/2^1)*sqrt(2)", "-hadamardEntry"),
    (1, 2): ("(1/2^1)", "1 / 2"),
    (-1, 2): ("(-1/2^1)", "-1 / 2"),
}


def coefficient(number, scale):
    if number == 0:
        return ENTRIES[0, 0]
    while scale >= 2 and number % 2 == 0:
        number //= 2
        scale -= 2
    return ENTRIES[number, scale]


def ordered_difference(goal):
    """Re-evaluate all entries independently, including the final rewire."""
    rows, order = goal["matrix_product"], goal["output_order"]
    width, claim = goal["width"], goal["contract"]["claim"]
    require(width in (1, 2) and sorted(order) == list(range(width)))
    require(claim == "I" or (width == 1 and claim == "Z"))
    require(rows and all(len(row) == width and all(c in ATOMS for c in row) for row in rows))
    require(len(rows) * 2 * width == goal["nodes"] <= 8192, "work_limit")
    values, scale = matrix(rows)
    target, _ = matrix([claim * width])
    dim = 2 ** width
    first, negative, aligned = None, True, True
    for r, c in product(range(dim), repeat=2):
        original = sum(((r >> i) & 1) << slot for i, slot in enumerate(order))
        number = values[original * dim + c]
        expected = target[r * dim + c]
        a = coefficient(number, scale)
        b = coefficient(expected, 0)
        negative &= a == coefficient(-expected, 0)
        aligned &= coefficient(values[r * dim + c], scale) == b
        if first is None and a != b:
            first = dict(row=r, column=c, implementation_row=original,
                         actual=a[0], expected=b[0]), a[1], b[1]
    if first:
        first[0]["kind"] = "phase" if negative else "axis_order" if aligned else "entry"
    return first


def label(index, width):
    if width == 1:
        return f"({index}:Fin 2)"
    return f"(({index % 2}:Fin 2),({index // 2}:Fin 2))"


# Derive the only non-integral coefficient relation from QPTL's proved H²
# equation. The native checker, audit set and QPTL imports stay unchanged.
H_RULES = """
private theorem h_sq : hadamardEntry * hadamardEntry = 1 / 2 := by
  have result := congrArg (fun m => m (0:Fin 2) (0:Fin 2)) hadamard_squared
  norm_num [denote, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at result
  rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0), mul_two]
  exact result

private theorem h_ne_one : hadamardEntry ≠ 1 := by
  intro e
  have t := h_sq
  rw [e] at t
  norm_num at t

private theorem h_ne_neg_one : hadamardEntry ≠ -1 := by
  intro e
  have t := h_sq
  rw [e] at t
  norm_num at t

private theorem h_ne_zero : hadamardEntry ≠ 0 := by
  intro e
  have t := h_sq
  rw [e] at t
  norm_num at t
"""


def entry_proof(goal, difference):
    witness, a, b = difference
    width = goal["width"]
    basis = ".bit" if width == 1 else "(.pair .bit .bit)"
    expected = ".z" if goal["contract"]["claim"] == "Z" else f"(.identity {basis})"
    rows = goal["matrix_product"]
    row = label(witness["row"], width)
    col = label(witness["column"], width)
    actual_row = f"(Prod.swap {row})" if goal["output_order"] == [1, 0] else row
    return f"""import QPTL.UnitaryEquiv
open QPTL.OrderedCircuit
namespace QDB
{H_RULES}
theorem original :
    let actual := denote {term(rows)} {actual_row} {col}
    let expected := denote {expected} {row} {col}
    actual = ({a}:ℂ) ∧ expected = ({b}:ℂ) ∧ actual ≠ expected := by
  norm_num [denote, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Prod.swap, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, mul_neg, neg_mul, h_sq, neg_eq_iff_eq_neg,
    h_ne_one, h_ne_neg_one, h_ne_zero]
#print axioms original
end QDB
"""


def ordered_execute(job):
    goal = job["obligation"]
    result = dict(status="inconclusive", obligation_sha256=job["obligation_sha256"])
    stage = "reconstruction"
    try:
        require(digest(canonical(goal)) == result["obligation_sha256"], "stale_goal")
        difference = ordered_difference(goal)
        require((difference[0] if difference else None) == job["comparison"]["witness"],
                "witness_disagreement")
        if difference:
            source = entry_proof(goal, difference)
            conclusion = "entry_inequality"
        else:
            require(goal["output_order"] == list(range(goal["width"])))
            stats = dict(work=0, applications=0, reuse=0, lemmas=0)
            source = render(dict(goal, claim=goal["contract"]["claim"]),
                            simple("unitary_equiv"), stats)
            conclusion = "operator_equality"
        stage = "environment"
        current, lean, path = inventory(Path(job["qptl"]), Path(job["native"]),
                                        goal["subject"]["compiler_release"])
        require(current == job["pin"], "environment_unavailable")
        stage = "proof"
        with tempfile.TemporaryDirectory() as temp:
            axioms = verify(lean, path, source, Path(temp))
        result.update(status="kernel_checked", conclusion=conclusion, axioms=axioms,
                      environment=current, lean_sha256=digest(source))
    except Refusal as error:
        result.update(reason=str(error))
    except subprocess.TimeoutExpired:
        result.update(reason=stage + "_timeout")
    except (OSError, subprocess.SubprocessError, ValueError, TypeError, KeyError,
            AttributeError, RecursionError, OverflowError):
        result.update(reason=stage + "_unavailable")
    return result


if __name__ == "__main__":
    print(canonical(ordered_execute(json.load(sys.stdin))), end="")
