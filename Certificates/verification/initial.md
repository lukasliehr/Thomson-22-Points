# Original census replay record

> See the [subsequent audit](README.md) for the latest verification.

All compiled programs in this work were built and run on Worldstream under `/home/lukas/thomson22_route`. The stage logs describe actual checks. The final package combines them with the same graph streams. The logs are evidence of runs, while acceptance always requires the inequalities and coverage arguments.

* [first.log](first.log) is the original unedited run from an extracted archive. Both local comparisons, the whole candidate graph, the analytic prerequisites, the generation hash, the complete first pass and the 98,282-record second pass succeeded. The wrapper then stopped while running the profile because the temporary copy lacked `local/graph.json`. This was a staging error after the list had been written.
* I corrected the staging command in [check.sh](../check.sh). [strong.log](strong.log) is the successful replay from the first-pass checkpoint in a fresh extracted copy. It recreated the 98,282-record digest, the all-contact list, the subdivision trees and the strict exclusion of the second trial graph. The last 62 records were reproduced byte for byte.
* The nonempty-weak-set branch used the same second-pass digest. Its [first log](../families/weak.log) and [retry log](../families/retry.log) come from the separate runs of the family checker on Worldstream. They are not part of the strong-only run.

I ran the final workflow by stage. There has been no single uninterrupted run of the combined final wrapper. The extraction audit also matched both family lists regenerated from the individual chunk outputs, and [the stream audit](audit.log) checks order and containment through both branches. Platform-sensitive floating-point optimization and LAPACK routines produce proposals. The arithmetic accepting a proposal is independent of its reported numerical margin. A different platform can produce a different list of unresolved cases. Reconcile such a change before making any claim based on the saved lists.

This version trusts the pinned plantri 5.8 generator, the exact-arithmetic and interval libraries and the verification code. The underlying mathematical implications, coverage, integer range arguments and implementations still warrant independent review. This is not a formal proof.
