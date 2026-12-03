OPENQASM 3.0;
include "stdgates.inc";
gate implementation a, b {
cx b, a;
}
