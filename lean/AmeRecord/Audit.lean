import AmeRecord.KernelRfl
import AmeRecord.FiniteField
import AmeRecord.HsdMds
import AmeRecord.RationalSdp
import AmeRecord.MixedPhase
import AmeRecord.FqGraphState
import AmeRecord.ExactTensor
import AmeRecord.Certificates.Cert_ame_15_8_fq_graph
import AmeRecord.Certificates.Cert_ame_17_8_fq_graph

namespace AmeRecord.Audit

/-- Number of promoted JSON certificates verified and compiled into this module. -/
def promotedCertificateCount : Nat := 2

/-- Manifest of `(filename, cert_type)` pairs audited at generation time. -/
def promotedManifest : List (String × String) :=
  [ ("ame_15_8_fq_graph.json", "fq_graph_state")
  , ("ame_17_8_fq_graph.json", "fq_graph_state") ]

end AmeRecord.Audit
