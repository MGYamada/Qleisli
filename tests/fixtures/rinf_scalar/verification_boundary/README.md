# Sparse matrices for the verification boundary

The six VM-22 matrix requests and their phase-negated controls are encoded here
as finite-matrix version 2. The working examples derive the expected operators
from the gates in `tests/verification_boundary.rs`. These byte snapshots were
computed independently from the original exact dyadics using rational Python
arithmetic. The original version 1 inputs and both versions of the QIRF
artifacts remain in `tests/fixtures/verification_v022/finite`. The native
verification now checks the version 2 requests against those artifacts and
asserts that the version 1 matrix requests are rejected.
