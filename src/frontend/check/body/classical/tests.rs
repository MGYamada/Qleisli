//! Original-source judgments. Execution of the shared projects is tested separately.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;

const TYPES: &str = "struct Ticket { valid: Bit } enum Status { Ready, Used }
    struct Empty {} enum Only { Here }";

fn check(source: &str) -> Result<()> {
    let module = crate::frontend::parser::parse_module(source)
        .unwrap_or_else(|error| panic!("{error:?}\n{source}"));
    program_with_sources(
        BTreeMap::from([("main", &module)]),
        BTreeMap::from([("main", source)]),
        SourceLimits::finite(),
        |_, _, _, _, _, _, _, _| Ok(()),
    )
    .map(|_| ())
}

fn accepts(body: &str) {
    let source = format!("{TYPES}\n{body}");
    check(&source).unwrap_or_else(|error| panic!("{error:?}\n{source}"));
}

fn moved(body: &str, name: &str) {
    let source = format!("{TYPES}\n{body}");
    let error = check(&source).unwrap_err();
    assert_eq!(error.code, "ownership", "{source}\n{error:?}");
    assert!(error.message.contains("moved classical value"), "{error:?}");
    assert!(error.message.contains(&format!("`{name}`")), "{error:?}");
    assert_eq!(error.boundary, None);
    let (module, first) = *error.related_declaration.unwrap();
    assert_eq!(module, "main");
    assert_eq!(&source[first.start..first.end], name);
    assert_eq!(&source[error.span.start..error.span.end], name);
    assert!(first.end <= error.span.start);
}

#[test]
fn nominal_identity_determines_moves_even_at_zero_width() {
    for ty in [
        "Ticket",
        "Status",
        "Empty",
        "Only",
        "((Bit,Ticket),Unit)",
        "(Bit,(Unit,Status))",
    ] {
        for prefix in ["classical fn", "fn"] {
            accepts(&format!("{prefix} unused(t:{ty})->Bit{{0}}"));
            moved(
                &format!("{prefix} duplicate(t:{ty})->({ty},{ty}){{(t,t)}}"),
                "t",
            );
        }
    }
}

#[test]
fn copy_exceptions_are_recursive_and_include_measurement_bits_and_empty_words() {
    accepts(
        "classical fn repeat(b:Bit)->(Bit,Bit){(b,b)}
        classical fn bits(w:Bits<0>)->(Bits<0>,Bits<0>){(w,w)}
        fn copy[const n:Nat](w:Bits<n>)->(Bits<n>,Bits<n>){(w,w)}
        fn both(t:(Unit,(Bits<0>,(Bit,Bits<3>))))->Unit{let _=(t,t); let _=t; ()}
        observe fn measured(q:Q<Bit>)->(Bit,Bit){let m=measure_z(q); (m,m)}",
    );
}

#[test]
fn opaque_basis_cannot_copy_a_future_nominal_actual() {
    accepts(
        "fn pass[const A:Basis](v:A)->A{v}
        fn bit(v:Bit)->(Bit,Bit){(pass[type(Bit)](v),v)}",
    );
    moved(
        "fn dup[const A:Basis](v:A)->(A,A){(v,v)} fn use_it(t:Ticket)->(Ticket,Ticket){dup[type(Ticket)](t)}",
        "v",
    );
    moved(
        "fn pass[const A:Basis](v:A)->A{v}
        fn ticket(t:Ticket)->(Ticket,Ticket){(pass[type(Ticket)](t),t)}",
        "t",
    );
}

#[test]
fn only_direct_copy_fields_preserve_the_record_in_both_grammars() {
    for prefix in ["classical fn", "fn"] {
        let defs = format!(
            "struct Holder{{ticket:Ticket,flags:(Unit,Bit)}}
            {prefix} forward(t:Ticket)->Ticket{{t}}"
        );
        accepts(&format!(
            "{defs}
            {prefix} inspect(t:Ticket)->(Bit,Bit,Ticket){{(t.valid,t.valid,t)}}
            {prefix} deep(h:Holder)->(Bit,(Unit,Bit),Holder){{(h.ticket.valid,h.flags,h)}}"
        ));
        for (ty, body, name) in [
            ("(Ticket,Ticket)", "(forward(t),t)", "t"),
            ("(Ticket,Bit)", "(forward(t),t.valid)", "t"),
            ("(Bit,Bit)", "(forward(t).valid,t.valid)", "t"),
            ("(Ticket,Bit)", "(h.ticket,h.ticket.valid)", "h"),
            ("(Holder,Bit)", "(h,h.ticket.valid)", "h"),
        ] {
            moved(
                &format!("{defs} {prefix} f(t:Ticket,h:Holder)->{ty}{{{body}}}"),
                name,
            );
        }
    }
}

#[test]
fn moves_use_binding_identities_and_written_argument_and_initializer_order() {
    accepts(
        "fn forward(t:Ticket)->Ticket{t}
        fn chain(t:Ticket)->Ticket{let u=t;let t=forward(u);let t=forward(t);t}
        fn branch(t:Ticket,b:Bit)->Ticket{
          let _=if b {let t=Ticket{valid:0};t} else {Ticket{valid:1}}; t
        }
        struct P { owner: Ticket, flag: Bit }
        fn build(t:Ticket)->P{P{flag:t.valid,owner:t}}",
    );
    for body in [
        "fn f(t:Ticket)->Ticket{let u=t;t}",
        "fn f(t:Ticket)->Ticket{let _=t;t}",
        "fn f(t:Ticket)->Bit{let (a,b)=(t,0);t.valid}",
        "fn f(t:(Ticket,Bit))->(Ticket,Bit){let (a,b)=t;t}",
        "fn use_two(a:Ticket,b:Ticket)->Unit{()} fn f(t:Ticket)->Unit{use_two(t,t)}",
        "struct P { flag:Bit,owner:Ticket } fn f(t:Ticket)->P{P{owner:t,flag:t.valid}}",
    ] {
        moved(body, "t");
    }
}

#[test]
fn conditional_moves_join_all_arms_including_nested_scopes() {
    accepts(
        "fn choose(t:Ticket,b:Bit)->Ticket{if b{t}else{t}}
        fn leave(t:Ticket,b:Bit)->Bit{let _=if b{let u=t;1}else{0};0}
        fn chain(t:Ticket,b:Bit)->Ticket{let t=if b{t}else{Ticket{valid:0}};t}",
    );
    for branch in [
        "if b {let u=t;0} else {1}",
        "if b {0} else {let t=t;1}",
        "if b {0} else {if b{let u=t;0}else{1}}",
        "if b {let _=t;1} else {let _=t;0}",
        "if static 0 == 0 {let _=t;0} else {1}",
    ] {
        moved(
            &format!("fn f(t:Ticket,b:Bit)->Bit{{let _={branch};t.valid}}"),
            "t",
        );
    }
    let source = format!(
        "{TYPES} fn f(t:Ticket,b:Bit)->Ticket{{
        let _=if b{{t}}else{{t}};t
    }}"
    );
    let error = check(&source).unwrap_err();
    assert_eq!(error.code, "ownership");
    assert_eq!(
        error.related_declaration.unwrap().1.start,
        source.find("t}else").unwrap()
    );
    assert_eq!(error.span.start, source.rfind(";t").unwrap() + 1);
}

#[test]
fn match_takes_the_discriminant_and_joins_every_enum_arm() {
    for prefix in ["classical fn", "fn"] {
        accepts(&format!(
            "{prefix} f(t:Ticket,s:Status)->Ticket{{
            match s{{Status::Ready=>t,Status::Used=>t}}
        }}"
        ));
        moved(
            &format!(
                "{prefix} f(s:Status)->Status{{
            match s{{Status::Ready=>s,Status::Used=>Status::Ready}}
        }}"
            ),
            "s",
        );
        for choices in [
            "t,Tag::B=>fresh(),Tag::C=>fresh()",
            "fresh(),Tag::B=>t,Tag::C=>fresh()",
            "fresh(),Tag::B=>fresh(),Tag::C=>t",
        ] {
            moved(
                &format!(
                    "enum Tag{{A,B,C}} classical fn fresh()->Ticket{{Ticket{{valid:0}}}}
                {prefix} f(t:Ticket,s:Tag)->(Ticket,Ticket){{(match s{{Tag::A=>{choices}}},t)}}"
                ),
                "t",
            );
        }
    }
}

#[test]
fn captured_values_move_once_or_travel_in_the_fold_carry() {
    accepts(
        "fn empty(t:Ticket)->Ticket{
            let _=for static i in 0..0 carry b=0 {let _=t;yield b;};t
        }
        fn singleton(t:Ticket)->Bit{for static i in 1..2 carry b=0 {let _=t;yield b;}}
        fn bounded[const n:Nat](t:Ticket)->Bit requires n<=1 {
            for static i in 0..n carry b=0 {let _=t;yield b;}
        }
        fn reads(t:Ticket)->Ticket{
            let _=for static i in 0..2 carry b=0 {yield t.valid;};t
        }
        fn thread(t:Ticket)->Ticket{for static i in 0..3 carry x=t {yield x;}}
        fn mixed(t:Ticket,q:Q<Unit>)->(Ticket,Q<Unit>){
            qfor static i in 0..2 carry (x,r)=(t,q) {yield (x,r);}
        }
        fn generic[const n:Nat](t:Ticket)->Ticket{
            let _=for static i in n..n carry b=0 {let _=t;yield b;};t
        }",
    );
    moved(
        "fn f(t:Ticket)->Ticket{let _=for static i in 0..1 carry b=0 {let _=t;yield b;};t}",
        "t",
    );
    moved(
        "fn f[const n:Nat](t:Ticket)->Ticket{
        let _=for static i in n..n+1 carry b=0 {let _=t;yield b;};t
    }",
        "t",
    );
    moved(
        "fn f(t:Ticket,q:Q<Unit>)->(Q<Unit>,Ticket){
        let r=qfor static i in 1..2 carry a=q {let _=t;yield a;};(r,t)
    }",
        "t",
    );
    moved(
        "fn f(t:Ticket)->Bit{
        for static i in 0..0 carry b=0 {let _=t;yield t.valid;}
    }",
        "t",
    );
    for interval in ["0..2", "0..n"] {
        let source = format!(
            "{TYPES} fn f[const n:Nat](t:Ticket)->Bit{{
            for static i in {interval} carry b=0 {{let _=t;yield b;}}
        }}"
        );
        let error = check(&source).unwrap_err();
        assert_eq!(error.code, "ownership");
        assert!(error.message.contains("carry"), "{error:?}");
    }
    let source = format!(
        "{TYPES} fn f(t:Ticket,q:Q<Unit>)->Q<Unit>{{
        qfor static i in 0..2 carry a=q {{let _=t;yield a;}}
    }}"
    );
    let error = check(&source).unwrap_err();
    assert_eq!(error.code, "ownership");
    assert!(error.message.contains("carry"), "{error:?}");
}

#[test]
fn ordinary_captures_and_basis_labels_keep_their_obligations() {
    moved(
        "classical fn yes(b:Bit)->Bit{b}
        fn f(q:Q<Bit>,t:Ticket)->(Q<Bit>,Ticket){
            let r=with_computed(q,yes){|a|let _=t;a};(r,t)
        }",
        "t",
    );
    moved(
        "fn f(q:Q<Ticket>)->Q<(Ticket,Ticket)>{basis q as t {(t,t)}}",
        "t",
    );
    accepts("fn f(q:Q<Ticket>)->Q<Ticket>{basis q as t {Ticket{valid:t.valid}}}");
}

#[test]
fn mixed_products_may_forget_classical_parts_but_never_quantum_owners() {
    for quantum in ["Q<Unit>", "Q<Bits<0>>", "Q<Bit>"] {
        accepts(&format!(
            "fn f(x:(Ticket,{quantum}))->{quantum}{{let (_,q)=x;q}}"
        ));
        for body in [
            "let _=x;()",
            "let (t,_)=x;()",
            "let (t,q)=x;()",
            "let y=(x,x);()",
            "()",
        ] {
            let source = format!("{TYPES} fn f(x:(Ticket,{quantum}))->Unit{{{body}}}");
            let error = check(&source).unwrap_err();
            assert_eq!(error.code, "ownership", "{error:?}");
            assert!(error.message.contains("quantum"), "{error:?}");
            assert!(error.related_declaration.is_none());
        }
    }
}
