/- Source-only. Literal residue pin, actual native β data and
straight disk tails feed the finite Ω recursion. Only the
initial high-reference class and metric τ paths remain input;
the latter are constructed by PrescribedFiniteShiftedPaths. -/
module
public import GeneralMultibrot.ActualB13B10ClassBridge
public import GeneralMultibrot.ActualB13NativeRankResidueFamily
public import GeneralMultibrot.ActualB13FiniteNativeOmegaRecursion
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal (add_mem)
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 7000000

theorem actual_straight_disk_tail {a:ℂ}(ha:a∈𝔻):
    FullPath 𝔻 a 0 (fun t:ℝ=>((1-t:ℝ):ℂ)*a):=by
  refine ⟨by fun_prop,?_,by simp,by simp⟩
  intro t ht
  have H:((1-t):ℝ)≥0:=sub_nonneg.2 ht.2
  have H':1-t+t=1:=by ring
  simpa[Complex.real_smul] using (convex_ball (0:ℂ) 1) ha (mem_ball_self one_pos) H ht.1 H'

theorem actual_native_residue_metric_recursion
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (Q:∀n i,LocalStrips T n i θ Cref)(F:∀n i,Fin (T.q n)→ℂ→ℂ)
    (hΦ:∀n i,(Q n i).Φ=(V.W n i).Φ)
    (hChild:∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j)
    (hFm:∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j)))
    (hFp:∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1)
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=
      X.cross.G n i j u∘(Q n i).childLift j)
    (n l:ℕ)(v:Fin (T.p (n+l)))
    (j:∀t:ℕ,Fin (T.q (n+t)))
    (hj:∀t,T.child (n+t) (T.residue n l v t) (j t)=T.residue n l v (t+1))
    {Emax Kshift:ℝ}(D:∀t:ℕ,SelectedNativeRankStepData X Emax Kshift (n+t)
          (T.residue n l v t) (j t) (j (t+1)))
    (h:ℕ→ℝ)(hh:∀t,h t∈Ioo 0 θ)(τ:ℕ→ℝ→ℂ)(p:ℂ)(ω₀ H₀:ℝ→ℂ):
    let k:ℕ→ℤ:=fun | 0=>0 | t+1=>(D t).shift
    let W:=fun t=>Q (n+t) (T.residue n l v t)
    let Φ:=fun t=>(W t).Φ
    let a:=fun t=>(W t).oldLift (j t) ((h t:ℂ)*I+k t)
    let b:=fun t=>(W t).childLift (j t) ((h (t+1):ℂ)*I)
    let q:=fun t (s:ℝ)=>((1-s:ℝ):ℂ)*a t
    let β:=fun t=>(criticalIter d c)^[(T.child (n+t) (T.residue n l v t) (j t)).val]∘
      actual_rank_partial_bridge (D t).census (D t).rank (T.cell (n+t+2)).y (D t).rectangle.base.α
        (1/(d:ℝ)^(T.p (n+t+1)))
    (∀t<l,Pth 𝔻 (a t) (b t) (τ t))→
    FullPath (positivePostcritical d c)ᶜ p (Φ 0 (a 0)) ω₀→
    Lnd (positivePostcritical d c)ᶜ (join ω₀ (Φ 0∘q 0)) H₀→
    ∀t≤l,FullPath (positivePostcritical d c)ᶜ p (Φ t (a t))
      (actualOmegaChain Φ τ ω₀ t)∧
      Lnd (positivePostcritical d c)ᶜ
        (join (actualOmegaChain Φ τ ω₀ t) (Φ t∘q t)) (actualRankReferenceChain β H₀ t):=by
  intro k W Φ a b q β hτ hΩ hH
  let G:=fun t=>(D t).G
  let rβ:=fun t=>(D t).path
  have hhS:∀t,(h t:ℂ)*I∈S θ:=by intro t;simpa[S] using hh t
  have ha:∀t,a t∈𝔻:=fun t=>(W t).oldMaps (j t) (add_mem (hhS t) (k t))
  have hTail:∀t≤l,FullPath 𝔻 (a t) 0 (q t):=fun t _=>actual_straight_disk_tail (ha t)
  have hPhys0:∀t,Φ t=(V.W (n+t) (T.residue n l v t)).Φ:=fun t=>hΦ _ _
  have hProjD:∀t≤l,ContinuousOn (Φ t) 𝔻:=by
    intro t ht
    exact (((W t).A.Qdiff.comp (W t).D.φd (W t).D.φb.mapsTo).comp (W t).cover.diff
      (fun z hz=>((W t).cover.maps hz).1)).continuousOn
  have hAvoid:∀t≤l,MapsTo (Φ t) 𝔻 (positivePostcritical d c)ᶜ:=by
    intro t ht
    rw[hPhys0]
    exact actual_B8_projection_avoids_full_positive_orbit hc _
  have hPin:∀t<l,a (t+1)=G t (b t):=by
    refine actual_native_residue_exact_height_pin X Q F hChild hFm hFp hOld n l v j hj h hh k G ?_
    intro t ht z hz
    exact (D t).native z hz
  have hPhys:∀t<l,∀z∈𝔻,Φ (t+1) (G t z)=Φ t z:=by
    intro t ht z hz
    rw[hPhys0,hPhys0,←hj t]
    exact (D t).Gphys z hz
  have hBeta:∀t<l,FullPath 𝔻 (G t 0) 0 (rβ t)∧EqOn (Φ (t+1)∘rβ t) (β t) (Icc 0 1):=by
    intro t ht
    refine ⟨(D t).pathDisk,?_⟩
    rw[hPhys0,←hj t]
    exact (D t).pathPhysical
  exact actual_finite_native_omega_recursion hProjD hAvoid
    (fun t _=>(D t).Gd.continuousOn) (fun t _=>(D t).Gm) hPhys hPin
    (fun t ht=>actual_full_path_iff_B10_pth.2 (hτ t ht)) hTail hBeta hΩ hH

end GeneralMultibrot.ActualNormalizedFilledEnd
