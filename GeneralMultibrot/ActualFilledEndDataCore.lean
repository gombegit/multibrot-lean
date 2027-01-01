/-
Private general-degree Multibrot. A genuinely constructed marked
filled end, with its physical immersion and two exact low filters.
Only the original bounded connected physical domain, full compact
hole and its actual exterior collar are inputs. The actual bounded
universal cover, sewing, analytic chart and all degree information
are results, not part of an assumed AL surface tower.
-/
module
public import GeneralMultibrot.CanonicalFullContinuumExterior
public import GeneralMultibrot.CanonicalUniversalEnd
public import GeneralMultibrot.AnnularCollarCover
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
noncomputable section
namespace GeneralMultibrot.ActualFilledEndData
set_option maxHeartbeats 1800000

/-- All data of the actual filled annular cover and its embedded
physical compact cap, including analytic coordinate comparison in a
whole physical V, not a global inverse for the immersion Q. -/
structure FilledEnd (Y K:Set ℂ) where
  φ:ℂ→ℂ
  θ:ℂ→ℂ
  P:ℂ→ℂ
  h:ℝ
  ext:ExteriorPair K φ θ
  U:UniversalEnd Y (𝓝ˢ K) θ P h
  D:Set ℂ
  C:Set ℂ
  V:Set ℂ
  Q:ℂ→ℂ
  J:ℂ→ℂ
  H:ℂ≃ₜℂ
  Dopen:IsOpen D
  Dbounded:IsBounded D
  Dsimply:IsSimplyConnected D
  Ccompact:IsCompact C
  CD:C⊆D
  Qdiff:DifferentiableOn ℂ Q D
  Qregular:∀z∈D,deriv Q z≠0
  Qcap:BijOn Q C K
  Vjordan:TauCeti.IsJordanDomain V
  KV:K⊆V
  HC:H '' K=C
  HV:H '' V⊆D
  Hdiff:DifferentiableOn ℂ H V
  QH:EqOn (Q∘H) id V
  Jdiff:DifferentiableOn ℂ J (roundAnnulus h)
  Jbij:BijOn J (roundAnnulus h) (D\C)
  Jproj:∀z∈verticalStrip h,Q (J (annularExp z))=P (I*z)
  low:∀O∈𝓝ˢ C,∃ε>0,∀z∈verticalStrip h,z.re<ε→J (annularExp z)∈O
  onto:∀t>0,∃O∈𝓝ˢ C,O∩(D\C)⊆(J∘annularExp) '' verticalStrip (min t h)
  exterior:MapsTo Q (D\C) Y


end GeneralMultibrot.ActualFilledEndData
