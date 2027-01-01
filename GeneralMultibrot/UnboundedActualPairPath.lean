/- Physical admissible-path predicate for an actual marked center and
its universal covers. No artificial model of the punctures is used. -/
module
public import GeneralMultibrot.UnboundedActualPairUndo
public import GeneralMultibrot.UnboundedShortenStrandGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real UpperHalfPlane ENNReal
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedShortenDiskAdapter
open GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.CenterPhaseDynamics
namespace GeneralMultibrot.UnboundedActualPairPath
set_option maxHeartbeats 2000000

/-- Green height and every genuine periodic-basin coordinate. -/
def PhysicalAdmissible (d n:ℕ) (c:ℂ) (G:MarkedPhaseFamily d n c) (z:ℂ):Prop:=
  greenPotential d c z≤1∧∀j<n,∀b:ℂ,‖b‖<1→G.H j b=z→(1:ℝ)/2≤‖b‖

def toHp (u:ℂ):ℍ:=UpperHalfPlane.ofComplex (cay UpperHalfPlane.I u)

lemma toHp_ycay [DynamicsDegree] (u:ℂ) (hu:‖u‖<1):ycay UpperHalfPlane.I (toHp u)=u:=by
  unfold toHp
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (cay_im _ hu)]
  exact ycay_cay _ hu

lemma ycay_toHp [DynamicsDegree] (z:ℍ):toHp (ycay UpperHalfPlane.I z)=z:=by unfold toHp;rw [cay_ycay,UpperHalfPlane.ofComplex_apply]

/-- An actual admissible path in the hyperbolic universal cover, from
the internal half-radius to the ray point at the specified depth. -/
def PairPath (d n:ℕ) (c:ℂ) (G:MarkedPhaseFamily d n c) (Q A:ℂ→ℂ)
    (α:ℝ) (L:ℝ→ℂ) (s K:ℝ):Prop:=
  ∃ γ:Path (toHp (A ((Real.log 2:ℂ)+angleLog α))) (toHp (L s)),
    eVariationOn γ univ≤ENNReal.ofReal K∧
    ∀t,PhysicalAdmissible d n c G (Q (ycay UpperHalfPlane.I (γ t)))

lemma PairPath.mono {d n:ℕ} {c:ℂ} {G:MarkedPhaseFamily d n c} {Q A:ℂ→ℂ}
    {α:ℝ} {L:ℝ→ℂ} {s K K':ℝ} (h:PairPath d n c G Q A α L s K) (hKK:K≤K'):
    PairPath d n c G Q A α L s K':=by
  obtain ⟨γ,hγ,hA⟩:=h;exact ⟨γ,hγ.trans (ENNReal.ofReal_le_ofReal hKK),hA⟩

/-- Length-bound version of the infimal path length: every strictly
larger real bound is realized by a genuine admissible path. -/
def PairLen (d n:ℕ) (c:ℂ) (G:MarkedPhaseFamily d n c) (Q A:ℂ→ℂ)
    (α:ℝ) (L:ℝ→ℂ) (s K:ℝ):Prop:=
  ∀ K'>K,PairPath d n c G Q A α L s K'

lemma PairLen.mono {d n:ℕ} {c:ℂ} {G:MarkedPhaseFamily d n c} {Q A:ℂ→ℂ}
    {α:ℝ} {L:ℝ→ℂ} {s K K':ℝ} (h:PairLen d n c G Q A α L s K) (hKK:K≤K'):
    PairLen d n c G Q A α L s K':=fun L' hL=>h _ (hKK.trans_lt hL)

lemma PairLen.of_path {d n:ℕ} {c:ℂ} {G:MarkedPhaseFamily d n c} {Q A:ℂ→ℂ}
    {α:ℝ} {L:ℝ→ℂ} {s K:ℝ} (h:PairPath d n c G Q A α L s K):
    PairLen d n c G Q A α L s K:=fun K' hK=>h.mono hK.le

end GeneralMultibrot.UnboundedActualPairPath
