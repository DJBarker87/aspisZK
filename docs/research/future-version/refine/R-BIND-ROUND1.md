# R-BIND round 1 handoff

Internal record. See [design and impact](R-BIND-DESIGN.md). All 14 PIN2 model/codec sources compiled byte-identically on Lean 4.36.0-rc2; no parser redesign or changed port theorem statement. Full theorem/hypothesis inventory: [source statements](r-bind/theorem-statements.json), [elaborated public statements and axioms](r-bind/host/audit-public.log). All are model theorems; no emitted serializer refinement is claimed.

The layout read agrees with the pinned Rust. R33 closure impact: 550 modules (Core, 12 direct, 537 further transitive), 537 still awaiting the dependent rebuild; cost estimate 48.7 minutes serial, with 44 older-toolchain proxies explicitly marked. Numeric top-theorem hypotheses and RHS are expected unchanged.

Validation: environment/pinned-emission hashes checked; 14 focused port compiles, one successful port statement/axiom audit and one successful baseline statement scan. All passed audits use only propext/Classical.choice/Quot.sound; no new hypotheses were added relative to PIN2. Three failed inspection-harness attempts are preserved below. No memory kill. No manifest, dependent rebuild, real-fixture parser check, or full emitted public_bytes equation was run. Shared dependencies were reused by reference; no object tree was copied. No wallet/key action occurred.

Source revision before lane: `64a6bda6a726a98c00725919665706b88bde1546`; research source revision: `90fd0362906d25d928893660db8d0cb45759a0e3`. Every target source hash, exact command and full cgroup receipt is in [compile-receipts.json](r-bind/host/compile-receipts.json).

| Target | Exit | Wall | Peak RSS KiB | Swap | Attempt |
| --- | ---: | --- | ---: | ---: | --- |
| R0P.Core | 0 | 0:03.79 | 3412768 | 0 | R-BIND-R0P_Core-1794814358827096602 |
| PublicOptionShape | 0 | 0:03.47 | 3403768 | 0 | R-BIND-PublicOptionShape-1794814404196639343 |
| R1SemanticPublicWire | 0 | 0:02.58 | 3414644 | 0 | R-BIND-R1SemanticPublicWire-1794814418403351592 |
| R1SemanticPublicWireRoundTrip | 0 | 0:06.71 | 3412544 | 0 | R-BIND-R1SemanticPublicWireRoundTrip-1794814421170476031 |
| R1SemanticPublicWireSound | 0 | 0:10.54 | 3434668 | 0 | R-BIND-R1SemanticPublicWireSound-1794814428061666600 |
| R1SemanticPublicWireInjective | 0 | 0:03.33 | 3410476 | 0 | R-BIND-R1SemanticPublicWireInjective-1794814438773349284 |
| R1SemanticPublicWireSurjective | 0 | 0:02.48 | 3409900 | 0 | R-BIND-R1SemanticPublicWireSurjective-1794814442302231972 |
| R1SemanticPublicByteBinding | 0 | 0:02.61 | 3413772 | 0 | R-BIND-R1SemanticPublicByteBinding-1794814444946380846 |
| R1SemanticPublicCodecComplete | 0 | 0:02.67 | 3416980 | 0 | R-BIND-R1SemanticPublicCodecComplete-1794814447747725991 |
| R1PublicByteCodec | 0 | 0:04.81 | 3429928 | 0 | R-BIND-R1PublicByteCodec-1794814450591476159 |
| R1PublicByteCodecLaws | 0 | 0:13.06 | 3438100 | 0 | R-BIND-R1PublicByteCodecLaws-1794814455638837972 |
| R1PublicCodecAgreement | 0 | 0:42.35 | 3460976 | 0 | R-BIND-R1PublicCodecAgreement-1794814468887013032 |
| PublicCodecAgreement | 0 | 0:34.14 | 3461252 | 0 | R-BIND-PublicCodecAgreement-1794814511403734233 |
| PIN2_PublicWireTeeth | 0 | 0:03.10 | 3422524 | 0 | R-BIND-PIN2_PublicWireTeeth-1794814545741045192 |
| BindPortAudit | 1 | 0:03.87 | 3417660 | 0 | R-BIND-BindPortAudit-1794814636574766588 |
| BindPortAudit | 0 | 0:05.18 | 3409776 | 0 | R-BIND-BindPortAudit-1794814682873869518 |
| BindImpactAudit | 1 | 0:06.50 | 4345556 | 0 | R-BIND-BindImpactAudit-1794814799598510151 |
| BindImpactAudit | 1 | 0:05.38 | 4358924 | 0 | R-BIND-BindImpactAudit-1794814834181526929 |
| BindImpactAudit | 0 | 0:22.21 | 4444484 | 0 | R-BIND-BindImpactAudit-1794814872264178661 |

Remaining blocker: lead review of the affected closure before its rebuild. Next deliverable: recompiled affected overlay, preserved binding fields through Public maps, the compiled real recorded accepted-run check, and then the emitted-byte join using P2-SEM when available.

**Status: target not yet established.**
