# ctadl-test-harness

The property-based, randomized and fuzz testing harness for ctadl
(`ctadl-rs`). It generates inputs, from access paths and IR programs up to
whole frontend programs, and checks ctadl's datatypes, readers, frontends,
index engine and query engine against laws, reference implementations and
the IR semantics. Runs may take a long time; thoroughness comes from
generation, not from hand-written cases. As it covers what ctadl's unit
tests check, those unit tests are removed from ctadl-rs.

`inventory.md` is the survey this work starts from: what in ctadl suits
such testing, and what already is.
