/-  True residue membership for every positive critical iterate;
uniform marked round holes have exact sibling separation and
nest inside the smaller parent ordinary collar. -/
module
public import GeneralMultibrot.ActualB13SideUniformSizeGeometry
public import GeneralMultibrot.ActualRoundNestedDiskInclusion
public import GeneralMultibrot.ActualPhysicalCenterPacking
@[expose] public section
noncomputable section
open Set Metric Topology Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_every_orbit_in_its_tower_residue
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)(n k:ℕ):
    criticalOrbit d c (k+1)∈T.K n ⟨k%T.p n,Nat.mod_lt _ (T.p_pos _)⟩:=by
  let f:=criticalIter d c
  let N:=T.p (n+1)
  let u:Fin N:=⟨k%N,Nat.mod_lt _ (T.p_pos (n+1))⟩
  let i:=actualChildParent T n u
  let j:=actualChildOrdinal T n u
  have hChild:T.child n i j=u:=actualChildParentOrdinal _ _ _
  have hi:i=⟨k%T.p n,Nat.mod_lt _ (T.p_pos _)⟩:=by
    apply Fin.ext
    exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have hInv:MapsTo (f^[N]) (littleFill (T.L (n+1))) (littleFill (T.L (n+1))):=
    fun z hz=>littleFill_return_invariant _ hz
  have h0:(f^[N*(k/N)]) 0∈littleFill (T.L (n+1)):=by
    rw[iterate_mul]
    exact (hInv.iterate (k/N)) (T.G (n+1)).zero
  have hRe:k+1=(u.val+1)+N*(k/N):=by
    dsimp[u,N]
    have H:=Nat.mod_add_div k (T.p (n+1))
    omega
  rw[←hi]
  refine mem_iUnion.2 ⟨j,?_⟩
  change (f^[k+1]) 0∈(f^[j.val*T.p n+i.val+1]) '' littleFill (T.L (n+1))
  have hu:j.val*T.p n+i.val=u.val:=congrArg Fin.val hChild
  rw[hu,hRe,iterate_add_apply]
  exact ⟨_,h0,rfl⟩

theorem actual_side_mark_round_hole_geometry
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}(T:Tower hd c b B)
    (M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)(hγ:0<γ)
    {Rsmall r Ls c₁:ℝ}(hRsmall:1<Rsmall)(hr:1<r)
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (hc₁:0<c₁)
    (hSep:2*r*c₁≤γ)
    (hIn:r*c₁≤Real.exp (-(2*π*roundEnergyBound Rsmall Ls+1))/2):
    let ρ:=fun n (j:Fin (T.p (n+1)))=>c₁*Metric.diam (T.K (n+1) j)
    (∀n j,0<ρ n j)∧
    (∀n (i j:Fin (T.p (n+1))),i≠j→∀z,‖z-orbitMark T (n+1) i‖<r*ρ n i→
      r*ρ n j≤‖z-orbitMark T (n+1) j‖)∧
    ∀n i j,ball (orbitMark T (n+1) (T.child n i j)) (r*ρ n (T.child n i j))⊆
      roundInside (T.K n i) (T.θ n i) Rsmall:=by
  intro ρ
  have hD(n:ℕ)(j:Fin (T.p (n+1))):0<Metric.diam (T.K (n+1) j):=
    Metric.diam_pos (T.flower_geometry hc (n+1) j).2.2.2 (T.flower_geometry hc (n+1) j).1.isBounded
  refine ⟨fun n j=>mul_pos hc₁ (hD n j),?_,?_⟩
  · intro n i j hneq z hi
    have hA:=M.allSeparation n i j hneq (orbitMark T (n+1) i) (actual_orbit_mark_mem_tower_flower T _ _)
      (orbitMark T (n+1) j) (actual_orbit_mark_mem_tower_flower T _ _)
    have hB:=M.allSeparation n j i hneq.symm (orbitMark T (n+1) j) (actual_orbit_mark_mem_tower_flower T _ _)
      (orbitMark T (n+1) i) (actual_orbit_mark_mem_tower_flower T _ _)
    rw[dist_comm] at hB
    have hsum:r*ρ n i+r*ρ n j≤dist (orbitMark T (n+1) i) (orbitMark T (n+1) j):=by
      have h₁:=mul_le_mul_of_nonneg_right hSep (hD n i).le
      have h₂:=mul_le_mul_of_nonneg_right hSep (hD n j).le
      dsimp[ρ]
      nlinarith
    have hTri:dist (orbitMark T (n+1) i) (orbitMark T (n+1) j)≤
          ‖z-orbitMark T (n+1) i‖+‖z-orbitMark T (n+1) j‖:=by
      calc
        _≤dist (orbitMark T (n+1) i) z+dist z (orbitMark T (n+1) j):=dist_triangle _ _ _
        _=‖z-orbitMark T (n+1) i‖+‖z-orbitMark T (n+1) j‖:=by
          rw[dist_comm (orbitMark T (n+1) i) z]
          simp only[dist_eq_norm]
    linarith
  · intro n i j z hz
    let x:=orbitMark T (n+1) (T.child n i j)
    have hx:x∈T.K n i:=M.nest n i j (actual_orbit_mark_mem_tower_flower T _ _)
    let ε:=Real.exp (-(2*π*roundEnergyBound Rsmall Ls+1))
    have hGeo:=T.flower_geometry hc n i
    by_contra hOut
    have H:=actual_collar_external_center_separation (Real.exp_pos _)
      (actual_round_inside_metric_separation hGeo.1 hGeo.2.1 hGeo.2.2.2.nonempty
        (T.exterior n i) hRsmall hLs0 hLs) hx hOut
    have hDparent:Metric.diam (T.K (n+1) (T.child n i j))≤Metric.diam (T.K n i):=
      Metric.diam_mono (M.nest n i j) hGeo.1.isBounded
    have hMul:r*ρ n (T.child n i j)≤ε/2*Metric.diam (T.K n i):=by
      change r*(c₁*Metric.diam (T.K (n+1) (T.child n i j)))≤_
      rw[←mul_assoc]
      exact (mul_le_mul_of_nonneg_right hIn (hD n _).le).trans
        (mul_le_mul_of_nonneg_left hDparent (by positivity))
    have hz':dist z x<r*ρ n (T.child n i j):=mem_ball.1 hz
    rw[dist_comm] at H
    exact not_lt_of_ge (hMul.trans H) hz'

end GeneralMultibrot.ActualNormalizedFilledEnd
