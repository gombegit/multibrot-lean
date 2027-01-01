/- The precise B8 compatibility input for B10: one actual filled
flower and its actual normalized punctured disk, with the selected
old and child ordinary exterior strip lifts. Nothing here assumes a
path or a path length in any restricted physical piece. -/
module
public import GeneralMultibrot.ActualPhaseABoundedUniformDescendants
public import GeneralMultibrot.ActualPhaseAUpperEndHeights
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.UnboundedDiskMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 3000000
local notation "𝔻"=>ball (0:ℂ) 1

def ordinaryPx (φ:ℂ→ℂ)(z:ℂ):ℂ:=φ (exp (-2*(π:ℂ)*I*z))

lemma ordinaryPx_norm_arg (z:ℂ):‖exp (-2*(π:ℂ)*I*z)‖=Real.exp (2*π*z.im):=by
  rw[norm_exp]
  congr 1
  simp [mul_re,mul_im] <;>ring

lemma ordinaryPx_theta_norm {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ){z:ℂ}(hz:0<z.im):
    ‖θ (ordinaryPx φ z)‖=Real.exp (2*π*z.im):=by
  have hArg:1<‖exp (-2*(π:ℂ)*I*z)‖:=by
    rw[ordinaryPx_norm_arg];exact Real.one_lt_exp_iff.2 (by positivity)
  rw[ordinaryPx,E.left _ hArg,ordinaryPx_norm_arg]

structure LocalStrips {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n))(θ C:ℝ) where
  A:FilledEnd (flowerComplement (p:=T.p n) (q:=T.q n) (T.L (n+1)) 1) (T.K n i)
  phyP:A.P=T.P n (T.idx n i)
  phyH:A.h=T.h n (T.idx n i)
  phyφ:A.φ=T.φ n i
  phyθ:A.θ=T.θ n i
  b0:ℂ
  hb0:b0∈A.C
  D:DiskCoordinates A.D b0
  p:ℂ→ℂ
  cover:Univ (𝔻\⋃j:Fin (T.q n),D.ψ '' (A.H '' T.K (n+1) (T.child n i j))) p
  oldLift:Fin (T.q n)→ℂ→ℂ
  childLift:Fin (T.q n)→ℂ→ℂ
  oldDiff:∀j,DifferentiableOn ℂ (oldLift j) (S θ)
  childDiff:∀j,DifferentiableOn ℂ (childLift j) (S θ)
  oldMaps:∀j,MapsTo (oldLift j) (S θ) 𝔻
  childMaps:∀j,MapsTo (childLift j) (S θ) 𝔻
  oldProject:∀j,∀z∈S θ,A.Q (D.φ (p (oldLift j z)))=ordinaryPx (T.φ n i) z
  childProject:∀j,∀z∈S θ,A.Q (D.φ (p (childLift j z)))=
    ordinaryPx (T.φ (n+1) (T.child n i j)) z
  oldNear:∀j,dd 0 (oldLift j ((θ/2:ℝ)*I))≤C
  childNear:∀j,dd 0 (childLift j ((θ/2:ℝ)*I))≤C
  oldOwnRing:∀j,∀z∈S θ,p (oldLift j z)∈D.ψ '' A.C∪
    (fun u:ℂ=>D.ψ (A.J (annularExp (-I*u)))) '' S (A.h/2)
  childOwnRing:∀j,∀z∈S θ,p (childLift j z)∈D.ψ '' A.C∪
    (fun u:ℂ=>D.ψ (A.J (annularExp (-I*u)))) '' S (A.h/2)

namespace LocalStrips
variable {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}{T:Tower hd c b B}
  {n:ℕ}{i:Fin (T.p n)}{θ C:ℝ}(W:LocalStrips T n i θ C)

abbrev X:Set ℂ:=W.D.ψ '' W.A.C
abbrev hole(j:Fin (T.q n)):Set ℂ:=W.D.ψ '' (W.A.H '' T.K (n+1) (T.child n i j))
abbrev Ω:Set ℂ:=𝔻\⋃j,W.hole j
abbrev Φ:ℂ→ℂ:=W.A.Q∘W.D.φ∘W.p

include W in
lemma avoid_parent_domain:flowerComplement (p:=T.p n) (q:=T.q n) (T.L (n+1)) 1⊆(T.K n i)ᶜ:=by
  intro z hz hk
  exact hz.2 (mem_iUnion.2 ⟨i,hk⟩)

lemma hole_subset (hc:c∈RepellingInfinite d)(j:Fin (T.q n)):W.hole j⊆W.X:=by
  change W.D.ψ '' (W.A.H '' T.K (n+1) (T.child n i j))⊆W.D.ψ '' W.A.C
  rw[←W.A.HC]
  exact image_mono (image_mono (T.child_subset hc n i j))

lemma hole_compact (hc:c∈RepellingInfinite d)(j:Fin (T.q n)):IsCompact (W.hole j):=by
  have hJ:=T.flower_geometry hc (n+1) (T.child n i j)
  have hSub:W.A.H '' T.K (n+1) (T.child n i j)⊆W.A.C:=by
    rw[←W.A.HC]
    exact image_mono (T.child_subset hc n i j)
  exact (hJ.1.image W.A.H.continuous).image_of_continuousOn (W.D.ψd.continuousOn.mono (hSub.trans W.A.CD))

lemma Ω_open (hc:c∈RepellingInfinite d):IsOpen W.Ω:=
  isOpen_ball.sdiff (isCompact_iUnion (W.hole_compact hc)).isClosed

lemma Φ_avoid (hc:c∈RepellingInfinite d)(j:Fin (T.q n)):
    MapsTo W.Φ 𝔻 (T.K (n+1) (T.child n i j))ᶜ:=by
  intro z hz
  have hpz:=W.cover.maps hz
  have hD:W.D.φ (W.p z)∈W.A.D:=W.D.φb.mapsTo hpz.1
  by_cases hC:W.D.φ (W.p z)∈W.A.C
  · obtain ⟨w,hw,he⟩:W.D.φ (W.p z)∈W.A.H '' T.K n i:=W.A.HC.symm ▸ hC
    have hProj:W.Φ z=w:=by
      change W.A.Q (W.D.φ (W.p z))=w
      rw[←he];exact W.A.QH (W.A.KV hw)
    rw[hProj]
    intro H
    exact hpz.2 (mem_iUnion.2 ⟨j,⟨W.A.H w,mem_image_of_mem _ H,by rw[he,W.D.right _ hpz.1]⟩⟩)
  · have H:=W.A.exterior ⟨hD,hC⟩
    exact fun h=>W.avoid_parent_domain H (T.child_subset hc n i j h)

end LocalStrips

end GeneralMultibrot.ActualPhaseAB10
