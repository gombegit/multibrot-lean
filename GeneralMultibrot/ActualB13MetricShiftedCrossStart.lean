/- Source only. A B10 integer-shifted sigma start must be joined to
the preceding literal B10 tau endpoint by its ACTUAL ordinary
horizontal loop. Through the retained cross map the complete
joined arm has one common normalized start and endpoint. The
loop can be kept as a class parameter; it cannot be deleted by
physical equality of its endpoints. -/
module
public import GeneralMultibrot.ActualB13PinnedLocalStripsRayClass
public import GeneralMultibrot.ActualB13PhysicalLoopClassGlue
import GeneralMultibrot.ActualB13LandedPrefixCmp
public import GeneralMultibrot.ActualB10PhysicalSidePaths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 3000000

def ordinaryHorizontalLoop (φ:ℂ→ℂ)(z:ℂ)(k:ℤ)(t:ℝ):ℂ:=
  ordinaryPx φ (z+(t:ℂ)*(k:ℂ))

theorem actual_retained_B10_shifted_cross_start
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (Q:∀n i,LocalStrips T n i θ Cref)
    (hΦ:∀n i,(Q n i).Φ=(V.W n i).Φ)
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=
        X.cross.G n i j u∘(Q n i).childLift j)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))(u:Fin (T.q (n+1)))
    {z:ℂ}(hz:z∈S θ)(k:ℤ)
    {a w:ℂ}{g h r:ℝ→ℂ}
    (hg:Pth 𝔻 a ((Q n i).childLift j z) g)
    (hh:Pth 𝔻 ((Q (n+1) (T.child n i j)).oldLift u (z+(k:ℂ))) w h)
    (hr:Pth 𝔻 (X.cross.G n i j u a) w r):
    Lnd (positivePostcritical d c)ᶜ
      (join (join ((Q n i).Φ∘g) (ordinaryHorizontalLoop (T.φ (n+1) (T.child n i j)) z k))
        ((Q (n+1) (T.child n i j)).Φ∘h))
      ((Q (n+1) (T.child n i j)).Φ∘r):=by
  let A:=Q n i
  let N:=Q (n+1) (T.child n i j)
  let s:ℝ→ℂ:=fun t=>z+(t:ℂ)*(k:ℂ)
  have hs:MapsTo s I₁ (S θ):=by
    intro t ht
    change (z+(t:ℂ)*(k:ℂ))∈S θ
    simpa[S,add_im,mul_im] using hz
  have hsc:Continuous s:=by dsimp[s];fun_prop
  let f:=A.childLift j∘s
  have hP:FullPath 𝔻 (A.childLift j z) (A.childLift j (z+(k:ℂ))) f:=
    ⟨(A.childDiff j).continuousOn.comp hsc.continuousOn hs,(A.childMaps j).comp hs,by simp[f,s],by simp[f,s]⟩
  have hPath:Pth 𝔻 a (A.childLift j (z+(k:ℂ))) (join g f):=
    actual_full_path_iff_B10_pth.1 ((actual_full_path_iff_B10_pth.2 hg).cat hP)
  have hh':Pth 𝔻 (X.cross.G n i j u (A.childLift j (z+(k:ℂ)))) w h:=by
    rw[hOld n i j u] at hh
    exact hh
  have H:=actual_retained_cross_step_class_for_chosen_X X n i j u hPath hh' hr
  rw[←hΦ n i,←hΦ (n+1) (T.child n i j),comp_join_eq] at H
  refine H.congr ?_ (fun _ _=>rfl)
  intro t ht
  have hf:EqOn (A.Φ∘f) (ordinaryHorizontalLoop (T.φ (n+1) (T.child n i j)) z k) I₁:=by
    intro v hv
    exact A.childProject j _ (hs hv)
  by_cases he:t≤1/2
  · by_cases h':2*t≤1/2
    · simp only[ActualB13LandedPathClass.join,if_pos he,if_pos h']
    · simp only[ActualB13LandedPathClass.join,if_pos he,if_neg h']
      exact hf ⟨by linarith[not_le.1 h'],by linarith⟩
  · simp only[ActualB13LandedPathClass.join,if_neg he]

end GeneralMultibrot.ActualNormalizedFilledEnd
