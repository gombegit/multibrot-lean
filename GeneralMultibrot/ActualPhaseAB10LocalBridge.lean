/- Genuine adjacent-level B10 bridge in the original physical
flower collar, excluding ALL its actual child ordinary collars.
Only actual B8 LocalStrips (marked maps, own-ring membership,
middle bound) is supplied, not the desired path class. -/
module
public import GeneralMultibrot.ActualPhaseAB10TowerCollars
public import GeneralMultibrot.ActualNormalizedRingDiameter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.AnnularCollarCover (annularExp)
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 5000000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_tower_low_bridge {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hB:0<B)(hc:c∈RepellingInfinite d)
    {θ Cref t Ls:ℝ}(hθ:0<θ)(ht:0<t)(htB:t<1/(2*B))
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    ∃ymax:ℝ,0<ymax∧ymax<θ∧∀ymin:ℝ,0<ymin→ymin≤ymax→
      ∃a Lb:ℝ,1<a∧0≤Lb∧∀n i (W:LocalStrips T n i θ Cref)
        (j:Fin (T.q n)),∀O:Set ℂ,
        PhysicalLowPiece (T.K n i) (T.P n (T.idx n i)) t
          (fun j:Fin (T.q n)=>T.K (n+1) (T.child n i j))
          (fun j:Fin (T.q n)=>T.θ (n+1) (T.child n i j)) a⊆O→
        ∀y∈Icc ymin ymax,∀y'∈Icc ymin ymax,
        Br W.Φ O Lb
          (W.oldLift j ((y:ℂ)*I)) (W.childLift j ((y':ℂ)*I)):=by
  obtain ⟨H,hH,hHeight⟩:=T.exists_all_height_upper hB hc hLs0 hLs
  let Kappa:=Real.exp (2*π*H)
  have hKappa:0<Kappa:=Real.exp_pos _
  let r₀:=1+Real.exp (-(32*π*Ls^2/(t/2)+1))
  let a₄:=1+Real.exp (-(32*π*Ls^2/(t/8)+1))
  have hr₀:1<r₀:=by dsimp[r₀];linarith [Real.exp_pos (-(32*π*Ls^2/(t/2)+1))]
  have ha₄:1<a₄:=by dsimp[a₄];linarith [Real.exp_pos (-(32*π*Ls^2/(t/8)+1))]
  let r:=Real.exp (2*π*(θ/2))
  have hr:1<r:=Real.one_lt_exp_iff.2 (by positivity)
  let ymax:=min (θ/2) (Real.log r₀/(4*π))
  have hymax:0<ymax:=lt_min (half_pos hθ) (by positivity [Real.log_pos hr₀])
  have hymaxθ:ymax<θ:=(min_le_left _ _).trans_lt (half_lt_self hθ)
  refine ⟨ymax,hymax,hymaxθ,?_⟩
  intro ymin hymin hyminmax
  obtain ⟨D₁,hD₁⟩:=strip_dd hθ hymin hymaxθ
  let C:=Cref+D₁
  obtain ⟨a,Lb,ha,hLb,hBridge⟩:=actual_marked_bush_low_bridge (H:=H)
    hKappa ht hLs0 hLs hr ha₄ Cref C
  have hRad:∀y∈Icc ymin ymax,1<Real.exp (2*π*y)∧Real.exp (2*π*y)<r₀:=by
    intro y hy
    refine ⟨Real.one_lt_exp_iff.2 (by positivity [hymin.trans_le hy.1]),?_⟩
    rw[←Real.exp_log (zero_lt_one.trans hr₀)]
    apply Real.exp_lt_exp.2
    have H:=mul_le_mul_of_nonneg_left (hy.2.trans (min_le_right _ _)) Real.two_pi_pos.le
    have he:2*π*(Real.log r₀/(4*π))=Real.log r₀/2:=by field_simp <;>ring
    rw[he] at H
    linarith [Real.log_pos hr₀]
  refine ⟨a,Lb,ha,hLb,?_⟩
  intro n i W j O hSub y hy y' hy'
  have hGeo:=T.flower_geometry hc n i
  obtain ⟨R,hR,hRlit,hRproj,hCap,hX,hXconn,hXnon,hXD,hX0⟩:=
    actual_normalized_physical_own_ring W.A hGeo.2.1 hGeo.2.2.2 W.hb0 W.D
  let X:=W.X
  have hRupper:R.h≤H:=by rw[hR,W.phyH];exact hHeight n i
  have hRdiam:1/Kappa≤Metric.diam X:=by
    have H':=actual_normalized_ring_diameter_lower hX hXnon R hX0
    have hE:1/Kappa=Real.exp (-(2*π*H)):=by dsimp[Kappa];rw[Real.exp_neg,one_div]
    rw[hE]
    exact (Real.exp_le_exp.2 (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 hRupper)])).trans H'
  have hp:Ecv X W.Ω W.p R:=⟨W.cover,W.Ω_open hc,sdiff_subset,
    fun z hz=>⟨hz.1,fun H=>by obtain ⟨k,hk⟩:=mem_iUnion.1 H;exact hz.2 (W.hole_subset hc k hk)⟩⟩
  have hSmall:t<W.A.h/2:=by
    rw[W.phyH]
    have H:=T.height_lower hB hc n i
    rw[show (1/(2*B):ℝ)=1/B/2 by ring] at htB
    linarith
  have hA4:roundInside (T.K n i) W.A.θ a₄⊆Lower (T.K n i) W.A.P (t/8):=by
    rw[W.phyθ,W.phyP]
    exact T.low_contains_ordinary hB hc (s:=t/8) (by positivity) (by linarith) hLs0 hLs n i
  have hMid:∀k:Fin (T.q n),∃u:ℂ,‖u‖<1∧dd 0 u≤Cref∧
      ‖T.θ (n+1) (T.child n i k) (W.Φ u)‖=r:=by
    intro k
    let v:ℂ:=((θ/2:ℝ):ℂ)*I
    have hv:v∈S θ:=by simp[v,S,half_pos hθ,half_lt_self hθ]
    refine ⟨W.childLift k v,mem_ball1.1 (W.childMaps k hv),W.childNear k,?_⟩
    change ‖T.θ (n+1) (T.child n i k) (W.A.Q (W.D.φ (W.p (W.childLift k v))))‖=r
    rw[W.childProject k v hv,ordinaryPx_theta_norm (T.exterior (n+1) (T.child n i k))
      (show 0<v.im from hv.1)]
    simp[v,r]
  have hOn:∀u∈W.X∪(fun v:ℂ=>W.D.ψ (W.A.J (annularExp (-I*v)))) '' S (W.A.h/2),
      u∈Lower X R.P (W.A.h/2):=by
    rintro u (H|⟨v,hv,rfl⟩)
    · exact Or.inl H
    · exact Or.inr ⟨v,hv,hRlit v (S_mono (by rw[hR];linarith [W.A.U.af.h_pos]) hv)⟩
  have hYs:(y:ℂ)*I∈S θ:=by simp[S,show 0<y from hymin.trans_le hy.1,hy.2.trans_lt hymaxθ]
  have hYs':(y':ℂ)*I∈S θ:=by simp[S,show 0<y' from hymin.trans_le hy'.1,hy'.2.trans_lt hymaxθ]
  have hOld:W.Φ (W.oldLift j ((y:ℂ)*I))∈Lower (T.K n i) W.A.P (t/2):=by
    rw[W.phyP]
    apply T.low_contains_ordinary hB hc (s:=t/2) (by positivity) (by linarith) hLs0 hLs n i
    change W.A.Q (W.D.φ (W.p (W.oldLift j ((y:ℂ)*I))))∈roundInside (T.K n i) (T.θ n i) r₀
    rw[W.oldProject _ _ hYs,actual_round_inside_eq (T.exterior n i)]
    refine Or.inr ⟨exp (-2*(π:ℂ)*I*((y:ℂ)*I)),?_,rfl⟩
    change 1<‖exp (-2*(π:ℂ)*I*((y:ℂ)*I))‖∧‖exp (-2*(π:ℂ)*I*((y:ℂ)*I))‖<r₀
    rw[ordinaryPx_norm_arg];simpa using hRad _ hy
  have hChild:W.Φ (W.childLift j ((y':ℂ)*I))∈Lower (T.K n i) W.A.P (t/2):=by
    rw[W.phyP]
    apply T.low_contains_ordinary hB hc (s:=t/2) (by positivity) (by linarith) hLs0 hLs n i
    apply actual_round_inside_mono (T.flower_geometry hc (n+1) (T.child n i j)).1
      (T.child_subset hc n i j) (T.exterior (n+1) (T.child n i j)) (T.exterior n i)
    change W.A.Q (W.D.φ (W.p (W.childLift j ((y':ℂ)*I))))∈_
    rw[W.childProject _ _ hYs',actual_round_inside_eq (T.exterior (n+1) (T.child n i j))]
    refine Or.inr ⟨exp (-2*(π:ℂ)*I*((y':ℂ)*I)),?_,rfl⟩
    change 1<‖exp (-2*(π:ℂ)*I*((y':ℂ)*I))‖∧‖exp (-2*(π:ℂ)*I*((y':ℂ)*I))‖<r₀
    rw[ordinaryPx_norm_arg];simpa using hRad _ hy'
  have H':=hBridge W.A W.D R hR hRproj hCap (T.domain_off n i) (by rw[W.phyH,W.phyP];exact T.physical_half_fibers n i)
    hSmall hRupper hX hXnon.nonempty hXD hRdiam hp
    (fun k:Fin (T.q n)=>T.K (n+1) (T.child n i k)) (T.child_subset hc n i)
    (fun k=>(T.flower_geometry hc (n+1) (T.child n i k)).1)
    (fun k=>T.exterior (n+1) (T.child n i k)) hA4 W.Φ rfl (W.Φ_avoid hc) hMid O (by rw[W.phyP];exact hSub)
    _ _ (mem_ball1.1 (W.oldMaps j hYs)) (mem_ball1.1 (W.childMaps j hYs'))
    (hD₁ _ (W.oldDiff j) (W.oldMaps j) Cref (W.oldNear j) _ hy)
    (hD₁ _ (W.childDiff j) (W.childMaps j) Cref (W.childNear j) _ hy')
    (hOn _ (W.oldOwnRing j _ hYs)) (hOn _ (W.childOwnRing j _ hYs')) hOld hChild
  exact H'

end GeneralMultibrot.ActualPhaseAB10
