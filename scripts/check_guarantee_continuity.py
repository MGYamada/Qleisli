#!/usr/bin/env python3
"""Checked current-artifact continuity for the two admitted QLV1 scopes.

Source-only validation checks saved identities; it does not claim to execute
Lean. The live path runs a fixed extractor against the already-built/audited
current environment. The explicit Basis extension also requires a fixed typed
representation transport proof and unchanged independent meanings/subject types.
Historical proof bodies are not compared; the closed types
still refer directly to the actual current checker and original-byte witness.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import gzip
import hashlib
import io
import lzma
from pathlib import Path
import subprocess

from check_constitution import require_fields
from check_ratification_packet import PacketError, checked_file, exact_keys, json_object, read_file

FIXTURE = "tests/fixtures/constitution_v030/initial-guarantees-continuity"
BASELINE_PATH = f"{FIXTURE}/baseline.json"
BASELINE_SHA256 = "b188c3290182fea743b35aa1e79c1a6815fbfcbfbe7223c063bd7395786c7ad0"
EXTRACTOR_PATH = f"{FIXTURE}/Extract.lean"
EXTRACTOR_SHA256 = "6668a374da66c2e6ead95da7da5a7b367cc847c8e8a966654ec46433704e9a77"
REVIEWED_PATH = f"{FIXTURE}/reviewed-expressions.json.gz"
CURRENT_PATH = f"{FIXTURE}/current-expressions.json.gz"
XZ_PATH = "tests/fixtures/constitution_v030/initial-guarantees-continuity/current-expressions.json.xz"
STDERR_PATH = f"{FIXTURE}/empty.stderr.txt"
ARGV = ["lake", "env", "lean", "-DwarningAsError=true", f"../{EXTRACTOR_PATH}"]
MAX_SNAPSHOT_BYTES = 16 * 1024 * 1024
MAX_STORED_SNAPSHOT_BYTES = MAX_SNAPSHOT_BYTES + 64 * 1024
XZ_MEMORY_LIMIT = 64 * 1024 * 1024


def require(condition, message):
    if not condition:
        raise PacketError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def decompressed(data):
    try:
        with gzip.GzipFile(fileobj=io.BytesIO(data)) as stream:
            result = stream.read(MAX_SNAPSHOT_BYTES + 1)
    except (OSError, EOFError) as error:
        raise PacketError("invalid compressed continuity expressions") from error
    require(len(result) <= MAX_SNAPSHOT_BYTES, "continuity expressions exceed the reviewed capacity")
    return result


def xz_decompressed(data):
    """Decode one bounded current Raw container, with no trailing member/data."""
    require(len(data) <= MAX_STORED_SNAPSHOT_BYTES, "compressed continuity expressions exceed capacity")
    try:
        stream = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=XZ_MEMORY_LIMIT)
        result = stream.decompress(data, max_length=MAX_SNAPSHOT_BYTES + 1)
    except lzma.LZMAError as error:
        raise PacketError("invalid or over-memory XZ continuity expressions") from error
    require(len(result) <= MAX_SNAPSHOT_BYTES, "continuity expressions exceed the reviewed capacity")
    require(stream.eof and not stream.unused_data, "incomplete or trailing XZ continuity expressions")
    require(stream.check == lzma.CHECK_CRC64, "unexpected XZ continuity integrity check")
    return result


def raw_snapshot(root, stdout):
    """The old materialized Raw binding and current XZ binding are explicit."""
    exact_keys(stdout, {"path", "compression", "sha256", "uncompressed_sha256"}, "Raw snapshot")
    pair = (stdout["path"], stdout["compression"])
    require(pair == (CURRENT_PATH, "gzip") or pair == (XZ_PATH, "xz"), "unexpected Raw snapshot path/compression")
    data = checked_file(root, stdout["path"], stdout["sha256"])
    require(len(data) <= MAX_STORED_SNAPSHOT_BYTES, "compressed continuity expressions exceed capacity")
    current = decompressed(data) if pair == (CURRENT_PATH, "gzip") else xz_decompressed(data)
    require(digest(current) == stdout["uncompressed_sha256"], "corrupt Raw snapshot")
    return current


def baseline(root, archive, *, lean435=False):
    result = json_object(checked_file(root, BASELINE_PATH, BASELINE_SHA256), "continuity baseline")
    require(result["historical_source_revision_sha256"] == archive["revision"]["sha256"],
            "continuity baseline does not bind the admitted historical source archive")
    require_fields(result["extractor"], dict(path=EXTRACTOR_PATH, sha256=EXTRACTOR_SHA256), "fixed continuity extractor")
    checked_file(root, EXTRACTOR_PATH, EXTRACTOR_SHA256)
    require(result["expressions"]["path"] == REVIEWED_PATH, "unexpected historical expression snapshot")
    data = decompressed(checked_file(root, REVIEWED_PATH, result["expressions"]["sha256"]))
    require(digest(data) == result["expressions"]["uncompressed_sha256"], "corrupt historical expression snapshot")
    for name, sha in result["generation_evidence"].items():
        checked_file(root, name, sha)
    approved_inputs = checked_lean435_basis(root)["current_inputs"] if lean435 else {}
    for name, sha in result["external_dependency_manifests"].items():
        require(archive["revision"]["files"][name] == sha, "wrong historical external dependency manifest")
        require(digest(read_file(root, name)) == (approved_inputs[name] if lean435 else sha),
                "external dependency manifest changed; the selected transport requires the admitted Lean/Std dependency basis")
    return result


def validate_identity(root, binding, revision, archive):
    """Validate recorded continuity evidence only; do not invoke Lean here."""
    exact_keys(binding, {"format", "version", "baseline", "extractor", "source_revision_sha256", "command", "stdout", "stderr"},
               "current continuity evidence")
    require_fields({key: binding[key] for key in ("format", "version", "baseline", "extractor")},
                   dict(format="qleisli.current-artifact-identity-transport", version=1,
                        baseline=dict(path=BASELINE_PATH, sha256=BASELINE_SHA256),
                        extractor=dict(path=EXTRACTOR_PATH, sha256=EXTRACTOR_SHA256)), "current continuity evidence")
    require(binding["source_revision_sha256"] == revision["sha256"],
            "stale continuity extraction: current source revision differs")
    expected = baseline(root, archive)
    require_fields(binding["stdout"], dict(path=CURRENT_PATH, compression="gzip", sha256=expected["expressions"]["sha256"],
                                          uncompressed_sha256=expected["expressions"]["uncompressed_sha256"]),
                   "current continuity expression identity")
    checked_file(root, CURRENT_PATH, binding["stdout"]["sha256"])
    require_fields(binding["stderr"], dict(path=STDERR_PATH, sha256=digest(b"")), "continuity stderr")
    checked_file(root, STDERR_PATH, digest(b""))
    require_fields(binding["command"], dict(argv=ARGV, cwd="lean", exit_code=0), "fixed continuity extraction command")
    return expected


# Fixed independent meanings and original-subject binding templates. A record
# cannot choose roots. This projection is only one prerequisite for checked
# representation transport; it does not replace the existing identity profile.
SEMANTIC_ROOTS = (
    "QleisliKernel.Semantics.Ownership.OwnershipSafe",
    "QleisliKernel.Semantics.ClassicalScope.ScopeSafe",
    "QleisliKernel.Semantics.Observation.Program",
)
BINDING_PREFIXES = (
    "QleisliKernel.Qirf.Artifact", "QleisliKernel.Qirf.Entry",
    "QleisliKernel.Qirf.Validity.Request", "QleisliKernel.Protocol.Validity.Acceptance",
)
ACTUAL_ENDPOINTS = (
    "QleisliKernel.Protocol.Validity.check",
    "QleisliKernel.Protocol.Validity.check_acceptance",
    "QleisliKernel.Protocol.Validity.check_ownershipSafe",
    "Qleisli.NativeValidity.check_scopeSafe",
)


def expression_name(value):
    require(type(value) is list and bool(value), "invalid elaborated name")
    tag = value[0]
    if tag == "anonymous":
        require(len(value) == 1, "invalid anonymous name")
        return ""
    require(tag in {"str", "num"} and len(value) == 3, "invalid elaborated name")
    require((tag == "str" and type(value[2]) is str)
            or (tag == "num" and type(value[2]) is int and value[2] >= 0),
            "invalid elaborated name component")
    parent = expression_name(value[1])
    return parent + ("." if parent else "") + str(value[2])


def expression_index(data):
    require(len(data) <= MAX_SNAPSHOT_BYTES, "continuity expressions exceed capacity")
    snapshot = json_object(data, "elaborated continuity expressions")
    exact_keys(snapshot, {"format", "version", "roots", "declarations"}, "elaborated snapshot")
    require_fields({key: snapshot[key] for key in ("format", "version")},
                   dict(format="qleisli.elaborated-continuity", version=1), "elaborated snapshot")
    require(type(snapshot["version"]) is int, "invalid snapshot version type")
    declarations = snapshot["declarations"]
    require(type(declarations) is list and len(declarations) <= 20000,
            "invalid continuity declaration inventory")
    result = {}
    for entry in declarations:
        exact_keys(entry, {"name", "module", "project", "declaration"}, "elaborated declaration")
        require(type(entry["project"]) is bool, "invalid project origin flag")
        expression_name(entry["module"])
        name = expression_name(entry["name"])
        require(name not in result, "duplicate elaborated declaration")
        result[name] = entry
    return snapshot["roots"], result


def expression_references(value, known):
    result = set()
    if type(value) is list:
        if value and type(value[0]) is str and value[0] in {"str", "num", "anonymous"}:
            name = expression_name(value)
            if name in known:
                result.add(name)
        for child in value:
            result.update(expression_references(child, known))
    elif type(value) is dict:
        for child in value.values():
            result.update(expression_references(child, known))
    return result


def compare_protected_projection(output, reviewed):
    """Check fixed meanings/templates only; NOT full continuity or proof replay.

    A transport caller must separately verify the immutable baseline, actual
    representation transport and freshly built success proofs. The v1 route
    below continues to require the entire historical expression identity.
    """
    old_roots, old = expression_index(reviewed)
    current_roots, current = expression_index(output)
    require(current_roots == old_roots, "changed continuity root selection")
    protected = set()
    pending = list(SEMANTIC_ROOTS)
    while pending:
        name = pending.pop()
        if name in protected:
            continue
        require(name in old, "missing historical independent meaning")
        protected.add(name)
        pending.extend(expression_references(old[name]["declaration"], old) - protected)
    semantic_count = len(protected)
    protected.update(ACTUAL_ENDPOINTS)
    protected.update(name for name in old if any(
        name == prefix or name.startswith(prefix + ".") for prefix in BINDING_PREFIXES))
    for name in sorted(protected):
        require(name in old and current.get(name) == old[name],
                "changed protected meaning or original-subject binding: " + name)
    return {"independent_meaning_declarations": semantic_count,
            "protected_declarations": len(protected)}


BASIS_FORMAT = "qleisli.current-artifact-basis-transport"
TRANSPORT_SOURCE = "lean/Qleisli/HistoricalRawBasisReview.lean"
TRANSPORT_SHA256 = "f5404fa0fd2997bdd88a25c6349ab7384ce3bf95e1deae5d7d3fdfeba1481c93"
TRANSPORT_REVIEW = f"{FIXTURE}/SuccessorReview.lean"
TRANSPORT_REVIEW_SHA256 = "faf7c5fcce367f1f18c764b0d0a5dc62accce4e22d66cc60796614c35a63f078"
TRANSPORT_STDOUT = "tests/fixtures/constitution_v030/initial-guarantees-continuity/successor-transport.stdout.txt"
TRANSPORT_STDOUT_SHA256 = "08508311b2d5fcbf4b62515b9d4b64b1f953ef727bacfbe8eb9197e3c2315204"
DENOTATION_REVIEW = f"{FIXTURE}/RecoveredBasisReview.lean"
DENOTATION_REVIEW_SHA256 = "8b57bbd9d849bb823dad8bf8b27462224a85e044b2b00fa2c69cd8648ab84537"
DENOTATION_ARGV = ["lake", "env", "lean", "-DwarningAsError=true", f"../{DENOTATION_REVIEW}"]
TRANSPORT_ARGV = ["lake", "env", "lean", "-DwarningAsError=true", f"../{TRANSPORT_REVIEW}"]
QIRF_SEMANTICS = "lean-kernel/QleisliKernel/Semantics/Qirf.lean"
QIRF_SEMANTICS_SHA256 = "1ea57e0728752984c35e51db44b4136374f50c1c6be9d6f47b0143556bacff60"


def validate(root, binding, revision, archive):
    # Default identity keeps the entire historical expression comparison.
    # This explicit profile additionally requires a fixed typed transport proof.
    require(type(binding) is dict, "invalid continuity evidence")
    if binding.get("format") in RAW_FORMATS:
        return validate_raw(root, binding, revision, archive)
    if binding.get("format") != BASIS_FORMAT:
        return validate_identity(root, binding, revision, archive)
    return validate_basis_record(root, binding, revision, archive)


def basis_transport_record():
    return dict(
        source=dict(path=TRANSPORT_SOURCE, sha256=TRANSPORT_SHA256),
        review=dict(path=TRANSPORT_REVIEW, sha256=TRANSPORT_REVIEW_SHA256),
        stdout=dict(path=TRANSPORT_STDOUT, sha256=TRANSPORT_STDOUT_SHA256),
        stderr=dict(path=STDERR_PATH, sha256=digest(b"")),
        command=dict(argv=TRANSPORT_ARGV, cwd="lean", exit_code=0))


def validate_basis_record(root, binding, revision, archive, *, projection=None, raw_container=False, lean435=False):
    projection = compare_protected_projection if projection is None else projection
    exact_keys(binding, {"format", "version", "baseline", "extractor", "source_revision_sha256",
                         "command", "stdout", "stderr", "transport"}, "basis transport evidence")
    require(type(binding["version"]) is int and binding["version"] == 1,
            "unsupported basis transport version")
    require_fields(binding["baseline"], dict(path=BASELINE_PATH, sha256=BASELINE_SHA256), "immutable baseline")
    require_fields(binding["extractor"], dict(path=EXTRACTOR_PATH, sha256=EXTRACTOR_SHA256), "fixed extractor")
    require(binding["source_revision_sha256"] == revision["sha256"], "stale continuity extraction")
    # Check proof identities before decoding and comparing the expression snapshots.
    require(type(binding["transport"]) is dict
            and type(binding["transport"].get("command")) is dict
            and type(binding["transport"]["command"].get("exit_code")) is int,
            "invalid transport exit code type")
    require_fields(binding["transport"], basis_transport_record(), "fixed checked basis transport")
    for path, sha in ((TRANSPORT_SOURCE, TRANSPORT_SHA256), (TRANSPORT_REVIEW, TRANSPORT_REVIEW_SHA256),
                      (TRANSPORT_STDOUT, TRANSPORT_STDOUT_SHA256), (QIRF_SEMANTICS, QIRF_SEMANTICS_SHA256)):
        checked_file(root, path, sha)
    require(revision["files"].get(TRANSPORT_SOURCE) == TRANSPORT_SHA256,
            "transport proof missing from current source closure")
    expected = baseline(root, archive, lean435=lean435)
    if raw_container:
        # Only validate_raw enables this; identity/Basis retain their gzip checks.
        current = raw_snapshot(root, binding["stdout"])
    else:
        exact_keys(binding["stdout"], {"path", "compression", "sha256", "uncompressed_sha256"}, "basis snapshot")
        require_fields({k: binding["stdout"][k] for k in ("path", "compression")},
                       dict(path=CURRENT_PATH, compression="gzip"), "basis snapshot")
        current = decompressed(checked_file(root, CURRENT_PATH, binding["stdout"]["sha256"]))
        require(digest(current) == binding["stdout"]["uncompressed_sha256"], "corrupt basis snapshot")
    reviewed = decompressed(checked_file(root, REVIEWED_PATH, expected["expressions"]["sha256"]))
    projection(current, reviewed)
    require_fields(binding["stderr"], dict(path=STDERR_PATH, sha256=digest(b"")), "continuity stderr")
    checked_file(root, STDERR_PATH, digest(b""))
    require(type(binding["command"]) is dict
            and type(binding["command"].get("exit_code")) is int,
            "invalid extraction exit code type")
    require_fields(binding["command"], dict(argv=ARGV, cwd="lean", exit_code=0), "fixed extraction command")
    return expected


def replay_transport(root):
    try:
        result = subprocess.run(TRANSPORT_ARGV, cwd=Path(root) / "lean", capture_output=True, check=False)
    except OSError as error:
        raise PacketError("cannot run fixed Lean basis transport review") from error
    require(result.returncode == 0, "Lean basis transport review failed: " +
            (result.stdout + result.stderr).decode(errors="replace")[:2000])
    require(result.stdout == checked_file(root, TRANSPORT_STDOUT, TRANSPORT_STDOUT_SHA256)
            and result.stderr == b"", "basis transport type/axiom evidence differs")


def compare_extraction(output, expected):
    require(len(output) <= MAX_SNAPSHOT_BYTES, "current continuity extraction exceeds the reviewed capacity")
    require(digest(output) == expected["expressions"]["uncompressed_sha256"],
            "current elaborated meaning, witness, or checker theorem type differs from the admitted identity baseline; "
            "representation-changing semantic transport is not implemented")


def replay(root, binding, revision, archive):
    """Replay fixed extraction and required transport after package build/audit."""
    if type(binding) is dict and binding.get("format") in RAW_FORMATS:
        return replay_raw(root, binding, revision, archive)
    expected = validate(root, binding, revision, archive)
    if binding.get("format") == BASIS_FORMAT:
        replay_transport(root)
    try:
        result = subprocess.run(ARGV, cwd=Path(root) / "lean", capture_output=True, check=False)
    except OSError as error:
        raise PacketError("cannot run continuity extraction in the already-built Lean environment") from error
    require(result.returncode == 0,
            "Lean continuity extraction failed: " + (result.stdout + result.stderr).decode(errors="replace")[:2000])
    require(result.stderr == b"", "unexpected Lean continuity extraction diagnostics")
    if binding.get("format") == BASIS_FORMAT:
        require(digest(result.stdout) == binding["stdout"]["uncompressed_sha256"],
                "fresh basis extraction differs from recorded evidence")
        reviewed = decompressed(checked_file(root, REVIEWED_PATH, expected["expressions"]["sha256"]))
        compare_protected_projection(result.stdout, reviewed)
        validate(root, binding, revision, archive)
    else:
        compare_extraction(result.stdout, expected)


# A fixed optional profile for operation-representation changes. A record cannot
# choose the renaming, semantic roots, proof, extractor, or original-byte types.
# The existing identity and Basis profiles retain their original checks.
RAW_FORMAT = "qleisli.current-artifact-raw-basis-transport"
RAW_EXTRACTOR = f"{FIXTURE}/RawExtract.lean"
RAW_EXTRACTOR_SHA256 = "451005a53ca4e5879d8c434fe037559d2d9791cb8f72e93d47e045eb32bde525"
RAW_ARGV = ["lake", "env", "lean", "-DwarningAsError=true", f"../{RAW_EXTRACTOR}"]
LEAN435_FORMAT = "qleisli.current-artifact-raw-basis-lean435-transport"
RAW_FORMATS = (RAW_FORMAT, LEAN435_FORMAT)
LEAN435_TOOLCHAIN = "leanprover/lean4:v4.35.0"
LEAN435_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
LEAN435_APPROVAL = "governance/guarantees/lean435-dependency-basis-approval.json"
LEAN435_APPROVAL_SHA256 = "b452954cdf852003891f1a39f530a61e17ad9ae3ed907617c68ad4f3bfe11954"
LEAN435_EXTRACTOR = "tests/fixtures/constitution_v030/initial-guarantees-continuity/RawExtractLean435.lean"
LEAN435_EXTRACTOR_SHA256 = "4800a4c66ebd2050f8b126d6d1f3709656f925fa45bf6e36a1ffa8828d0e55ad"
LEAN435_ARGV = [*RAW_ARGV[:-1], f"../{LEAN435_EXTRACTOR}"]
RAW_REVIEW = f"{FIXTURE}/RawTransportReview.lean"
RAW_REVIEW_SHA256 = "4e31a7e5c330f69461b06172bcf13987748e55234f79c318d8db55287cecadd4"
RAW_REVIEW_ARGV = ["lake", "env", "lean", "-DwarningAsError=true", f"../{RAW_REVIEW}"]
RAW_STDOUT = f"{FIXTURE}/raw-transport.stdout.txt"
RAW_STDOUT_SHA256 = "3d8928a7f0b9ddf58e67687be42e25f21e407503968fb35090a6946e4c1107e4"
RAW_SOURCES = {
    "lean/Qleisli/HistoricalBasis.lean": "59d0e7c16c5d0a9d03bee464557e6983eb2a94bb30fdd496114e228187486687",
    "lean/Qleisli/HistoricalDenotation.lean": "e58527bf80f34c759c2deaa540012061ac0aa6750c29b1449b09669659f75573",
    "lean/Qleisli/RawRepresentationTransport.lean": "dd6058a6839ee50632650ca927df6cddbe8dbea78d10c0cdfe3e55d636d3b262",
    "lean/Qleisli/Semantics/RawLegacy/Raw.lean": "f3b619f251d22725772affb0a225ca2b7acf2dda0cb53a635a8e227d06769e17",
    "lean/Qleisli/Semantics/RawLegacy/RawTrace.lean": "4c5263502ef1cf7194942501767a8165a6b147c1d2705eda596dbc48d3dc1e4b",
    "lean/Qleisli/Semantics/RawLegacy/Observation.lean": "6eb819974ade42498ca64347e86df9d0f7e07c9380e708d1a5df1d7f13777873",
    "lean/Qleisli/Semantics/RawLegacy/Ownership.lean": "f4fa8a81779f00efab88ecd20553e712fc8fd5176f7c498e5b70357cf1cf8dde",
    "lean/Qleisli/Semantics/RawLegacy/ClassicalScope.lean": "910243bc1d616869eb3e9085ddbbbbea1c9e36d8b3b8f41537e0e65abed4c375",
}
RAW_PREFIXES = {
    "Raw": ("Op", "Program", "Event"),
    "RawTrace": ("step",),
    "Observation": ("Op", "Program"),
    "Ownership": ("outputs", "allocated", "Access", "Pure", "Step", "Run", "OwnershipSafe"),
    "ClassicalScope": ("Step", "Run", "ScopeSafe"),
}
RAW_RENAMES = {
    f"QleisliKernel.Semantics.{module}.{name}": f"Qleisli.Semantics.RawLegacy.{module}.{name}"
    for module, names in RAW_PREFIXES.items() for name in names
}
# These generated match helpers were checked by their full elaborated types and
# bodies. This is a closed mapping, not matching arbitrary generated names.
RAW_RENAMES.update({
    f"QleisliKernel.Semantics.RawTrace.step.match_{old}":
        f"Qleisli.Semantics.RawLegacy.RawTrace.step.match_{new}"
    for old, new in ((3, 5), (5, 7), (7, 9))
})


def raw_rename(name):
    for before, after in sorted(RAW_RENAMES.items(), key=lambda pair: len(pair[0]), reverse=True):
        if name == before or name.startswith(before + "."):
            return after + name[len(before):]
    return name


def elaborated_name(name):
    result = ["anonymous"]
    for part in name.split("."):
        result = ["num", result, int(part)] if part.isdecimal() else ["str", result, part]
    return result


def raw_convert(value, *, rename=True):
    """Only rename fixed constants and alpha-normalize bound display names.

    De Bruijn indices, binder kinds, types, values, constructor counts and
    bodies are retained. Free variables are already rejected by the extractor.
    """
    if type(value) is list:
        if value and type(value[0]) is str and value[0] in {"anonymous", "str", "num"}:
            name = expression_name(value)
            mapped = raw_rename(name) if rename else name
            return value if mapped == name else elaborated_name(mapped)
        result = [raw_convert(child, rename=rename) for child in value]
        if result and type(result[0]) is str and result[0] in {"lam", "forall", "let"}:
            require(len(result) >= 2, "malformed bound expression")
            result[1] = ["anonymous"]
        return result
    if type(value) is dict:
        return {key: raw_convert(child, rename=rename) for key, child in value.items()}
    return value


def compare_raw_projection(output, reviewed):
    old_roots, old = expression_index(reviewed)
    current_roots, current = expression_index(output)
    require(current_roots == old_roots + [raw_convert(name) for name in old_roots[:3]],
            "changed raw continuity root selection")
    protected, pending = set(), list(SEMANTIC_ROOTS)
    while pending:
        name = pending.pop()
        if name in protected:
            continue
        require(name in old, "missing historical independent meaning")
        protected.add(name)
        pending.extend(expression_references(old[name]["declaration"], old) - protected)
    for name in sorted(protected):
        mapped = raw_rename(name)
        expected = raw_convert(old[name])
        if mapped != name:
            module = expression_name(old[name]["module"]).rsplit(".", 1)[-1]
            expected["module"] = elaborated_name("Qleisli.Semantics.RawLegacy." + module)
        require(mapped in current and raw_convert(current[mapped], rename=False) == expected,
                "changed historical Raw meaning: " + name)
    # These types still mention the actual current checker, decoded artifact,
    # original bytes and selected root. They are NOT renamed or alpha-relaxed.
    bindings = set(ACTUAL_ENDPOINTS)
    bindings.update(name for name in old if any(
        name == prefix or name.startswith(prefix + ".") for prefix in BINDING_PREFIXES))
    for name in sorted(bindings):
        require(name in old and current.get(name) == old[name],
                "changed original-subject binding: " + name)
    return dict(independent_meaning_declarations=len(protected), protected_bindings=len(bindings))


def recovered_basis_record():
    empty = dict(path=STDERR_PATH, sha256=digest(b""))
    return dict(review=dict(path=DENOTATION_REVIEW, sha256=DENOTATION_REVIEW_SHA256),
                stdout=empty, stderr=empty.copy(),
                command=dict(argv=DENOTATION_ARGV, cwd="lean", exit_code=0))


def raw_transport_record():
    return dict(sources=RAW_SOURCES.copy(), recovered_basis=recovered_basis_record(), review=dict(path=RAW_REVIEW, sha256=RAW_REVIEW_SHA256),
                stdout=dict(path=RAW_STDOUT, sha256=RAW_STDOUT_SHA256),
                stderr=dict(path=STDERR_PATH, sha256=digest(b"")),
                command=dict(argv=RAW_REVIEW_ARGV, cwd="lean", exit_code=0))


def lean435_approval_ref():
    return dict(path=LEAN435_APPROVAL, sha256=LEAN435_APPROVAL_SHA256)


def checked_lean435_basis(root):
    approval = json_object(checked_file(root, LEAN435_APPROVAL, LEAN435_APPROVAL_SHA256),
                           "approved Lean dependency basis")
    require_fields({key: approval[key] for key in ("toolchain", "lean_commit", "extractor")},
                   dict(toolchain=LEAN435_TOOLCHAIN, lean_commit=LEAN435_COMMIT,
                        extractor=dict(path=LEAN435_EXTRACTOR, sha256=LEAN435_EXTRACTOR_SHA256)),
                   "approved Lean dependency basis")
    for name, sha in approval["current_inputs"].items():
        checked_file(root, name, sha)
    checked_file(root, LEAN435_EXTRACTOR, LEAN435_EXTRACTOR_SHA256)
    return approval


def raw_extraction(profile):
    if profile == LEAN435_FORMAT:
        return dict(path=LEAN435_EXTRACTOR, sha256=LEAN435_EXTRACTOR_SHA256), LEAN435_ARGV
    require(profile == RAW_FORMAT, "unsupported Raw transport format")
    return dict(path=RAW_EXTRACTOR, sha256=RAW_EXTRACTOR_SHA256), RAW_ARGV


def validate_raw(root, binding, revision, archive):
    profile = binding["format"]
    extractor, argv = raw_extraction(profile)
    lean435 = profile == LEAN435_FORMAT
    fields = {"format", "version", "baseline", "extractor", "source_revision_sha256",
              "command", "stdout", "stderr", "transport", "raw_transport"}
    exact_keys(binding, fields | ({"dependency_basis"} if lean435 else set()), "Raw transport evidence")
    # Reuse the mandatory Basis proof/closure/evidence checks; the new extractor
    # supplies both the current binding roots and frozen old-operation meanings.
    adapted = dict(binding)
    raw_transport = adapted.pop("raw_transport")
    if lean435:
        require_fields(adapted.pop("dependency_basis"), lean435_approval_ref(), "approved Lean dependency basis")
    require_fields(adapted["extractor"], extractor, "fixed Raw extractor")
    require(type(adapted["command"]) is dict and type(adapted["command"].get("exit_code")) is int,
            "invalid Raw extraction exit code type")
    require_fields(adapted["command"], dict(argv=argv, cwd="lean", exit_code=0), "fixed Raw extraction command")
    adapted.update(format=BASIS_FORMAT, extractor=dict(path=EXTRACTOR_PATH, sha256=EXTRACTOR_SHA256),
                   command=dict(argv=ARGV, cwd="lean", exit_code=0))
    require_fields(raw_transport, raw_transport_record(), "fixed checked Raw transport")
    require(type(raw_transport["command"]["exit_code"]) is int, "invalid Raw transport exit code type")
    require(type(raw_transport["recovered_basis"]["command"]["exit_code"]) is int,
            "invalid denotation review exit code type")
    retired = {"lean/Qleisli/FiniteBasisTransport.lean", "lean/Qleisli/HistoricalBasisReview.lean"}
    require(retired.isdisjoint(revision["files"]), "retired basis proof in current source closure")
    checked_file(root, DENOTATION_REVIEW, DENOTATION_REVIEW_SHA256)
    for path, sha in RAW_SOURCES.items():
        checked_file(root, path, sha)
        require(revision["files"].get(path) == sha, "Raw transport proof missing from current source closure")
    for path, sha in ((extractor["path"], extractor["sha256"]), (RAW_REVIEW, RAW_REVIEW_SHA256),
                      (RAW_STDOUT, RAW_STDOUT_SHA256)):
        checked_file(root, path, sha)
    return validate_basis_record(root, adapted, revision, archive, projection=compare_raw_projection,
                                  raw_container=True, lean435=lean435)


def replay_raw(root, binding, revision, archive):
    expected = validate_raw(root, binding, revision, archive)
    replay_transport(root)
    _, extraction_argv = raw_extraction(binding["format"])
    for argv, expected_stdout, label in (
        (DENOTATION_ARGV, b"", "recovered basis denotation review"),
        (RAW_REVIEW_ARGV, checked_file(root, RAW_STDOUT, RAW_STDOUT_SHA256), "Raw typed transport review"),
        (extraction_argv, raw_snapshot(root, binding["stdout"]), "Raw extraction"),
    ):
        try:
            result = subprocess.run(argv, cwd=Path(root) / "lean", capture_output=True, check=False)
        except OSError as error:
            raise PacketError("cannot run " + label) from error
        require(result.returncode == 0 and result.stderr == b"" and result.stdout == expected_stdout,
                "failed or differing fresh " + label)
        if argv == extraction_argv:
            reviewed = decompressed(checked_file(root, REVIEWED_PATH, expected["expressions"]["sha256"]))
            compare_raw_projection(result.stdout, reviewed)
    validate_raw(root, binding, revision, archive)
