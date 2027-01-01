/- All positive critical iterates are in the actual next-stage
phase union. The normalized disk projection of the chosen B8
child-complement therefore avoids the FULL positive postcritical
orbit, not just a finite list of displayed divisor marks.
Reconstructed unverified. -/
module
public import GeneralMultibrot.ActualB8PhaseData
public import GeneralMultibrot.ActualB13PostcriticalAvoidanceCore
public import GeneralMultibrot.ActualPhaseARoundReturnPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseAGlobalStarWidths
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_positive_postcritical_in_flowers {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)
    {c:ℂ}(L:LittleReturn d c (p*q))(G:ReturnGeom L):
    positivePostcritical d c⊆⋃i:Fin p,actualFlower L i:=by
  rintro z ⟨k,rfl⟩
  let f:=criticalIter d c
  let N:=p*q
  have hN:0<N:=Nat.mul_pos hp hq
  let u:Fin N:=⟨k%N,Nat.mod_lt _ hN⟩
  obtain ⟨i,j,he⟩:=childPhase_surjective_pair (p:=p) (q:=q) u
  have hInv:MapsTo (f^[N]) (littleFill L) (littleFill L):=
    fun z hz=>littleFill_return_invariant _ hz
  have h0:(f^[N*(k/N)]) 0∈littleFill L:=by
    rw[iterate_mul]
    exact (hInv.iterate (k/N)) G.zero
  have hRe:k+1=(u.val+1)+N*(k/N):=by
    dsimp[u]
    have H:=Nat.mod_add_div k N
    omega
  refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,?_⟩⟩
  change (f^[k+1]) 0∈(f^[j.val*p+i.val+1]) '' littleFill L
  have hu:j.val*p+i.val=u.val:=congrArg Fin.val he
  refine ⟨(f^[N*(k/N)]) 0,h0,?_⟩
  rw[hu,←iterate_add_apply,←hRe]

theorem actual_tower_children_disjoint {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)
    {i j:Fin (T.p n)}(hij:i≠j):
    Disjoint (T.K n i) (T.K n j):=by
  have hGeo:=actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n) (show (0:ℝ)<1 by norm_num)
    (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1)) (T.cell n) (T.cell (n+1)) (T.nest n)
  exact ((T.cell n).disjoint hij).mono (hGeo i).2.2.2.2.2.2 (hGeo j).2.2.2.2.2.2

theorem actual_B8_projection_avoids_all_next_children {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B m H C:ℝ}
    {T:Tower hd c b B}(hc:c∈RepellingInfinite d){n:ℕ}{i:Fin (T.p n)}
    (W:B8PhaseData T n i m H C):
    MapsTo W.Φ 𝔻 (⋃k:Fin (T.p (n+1)),T.K (n+1) k)ᶜ:=by
  intro z hz
  have hp:W.p z∈W.Ω:=W.cover.maps hz
  have hpD:W.p z∈𝔻:=hp.1
  let u:=W.D.φ (W.p z)
  have hu:u∈W.A.D:=W.D.φb.mapsTo hpD
  have huψ:W.D.ψ u=W.p z:=W.D.right _ hpD
  have hChild(k:Fin (T.p (n+1))):∃i':Fin (T.p n),∃j:Fin (T.q n),k=T.child n i' j:=by
    obtain ⟨i',j,he⟩:=childPhase_surjective_pair (p:=T.p n) (q:=T.q n) k
    exact ⟨i',j,he.symm⟩
  by_cases hC:u∈W.A.C
  · obtain ⟨x,hx,hxu⟩:u∈W.A.H '' T.K n i:=W.A.HC.symm ▸ hC
    have hxP:W.Φ z=x:=by
      change W.A.Q u=x
      rw[←hxu]
      exact W.A.QH (W.A.KV hx)
    intro h
    obtain ⟨k,hk⟩:=mem_iUnion.1 h
    obtain ⟨i',j,rfl⟩:=hChild k
    have hxT:x∈T.K (n+1) (T.child n i' j):=hxP ▸ hk
    have hxK:T.K (n+1) (T.child n i' j)⊆T.K n i':=T.child_subset hc n i' j
    have hi':i'=i:=by
      by_contra hne
      exact disjoint_left.1 (actual_tower_children_disjoint T hc n hne) (hxK hxT) hx
    subst i'
    have hxZ:W.p z∈W.Z j:=by
      change W.p z∈W.D.ψ '' (W.A.H '' T.K (n+1) (T.child n i j))
      rw[←huψ,←hxu]
      exact mem_image_of_mem _ (mem_image_of_mem _ hxT)
    exact hp.2 (mem_iUnion.2 ⟨j,hxZ⟩)
  · have hOut:W.A.Q u∈flowerComplement (p:=T.p n) (q:=T.q n) (T.L (n+1)) 1:=W.A.exterior ⟨hu,hC⟩
    intro h
    obtain ⟨k,hk⟩:=mem_iUnion.1 h
    obtain ⟨i',j,rfl⟩:=hChild k
    exact hOut.2 (mem_iUnion.2 ⟨i',T.child_subset hc n i' j hk⟩)

theorem actual_B8_projection_avoids_full_positive_orbit {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B m H C:ℝ}
    {T:Tower hd c b B}(hc:c∈RepellingInfinite d){n:ℕ}{i:Fin (T.p n)}
    (W:B8PhaseData T n i m H C):
    MapsTo W.Φ 𝔻 (positivePostcritical d c)ᶜ:=by
  have hC:=actual_B8_projection_avoids_all_next_children hc W
  have hSub:positivePostcritical d c⊆⋃k:Fin (T.p (n+1)),T.K (n+1) k:=
    actual_positive_postcritical_in_flowers hd (T.p_pos (n+1))
      (show 0<T.q (n+1) by have:2≤T.q (n+1):=(T.qBound (n+1)).1;omega)
      (T.L (n+2)) (T.G (n+2))
  exact hC.mono_right (compl_subset_compl.2 hSub)

end GeneralMultibrot.ActualNormalizedFilledEnd
