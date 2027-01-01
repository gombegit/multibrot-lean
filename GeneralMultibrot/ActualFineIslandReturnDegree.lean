/-
Private all-degree Multibrot AL S4. Exact regular-fiber multiplicity
on the actual periodic fine inverse component under arbitrary finite
return length. Each local degree factor comes from the true compact
inverse component's physical critical-value membership, never a
global d^t bound or an assumed combinatorial branch choice.
-/
module
public import GeneralMultibrot.ActualFineIslandComponentChain
public import GeneralMultibrot.ActualCompactInverseIslandClopen

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualFineIslandLocalDegree
open GeneralMultibrot.ActualCompactInverseIslandClopen GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleReturnGeometry
open scoped Classical
noncomputable section
namespace GeneralMultibrot.ActualFineIslandReturnDegree
set_option maxHeartbeats 1800000

/-- Narrow re-use of the already checked compact component onto argument
from ActualFineIslandMarkCensus; independent of ray/Phase A imports. -/
private theorem actual_inverse_component_contains_every_mark {d:ℕ}(hd:2≤d)(c:ℂ)(t:ℕ)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K){z y:ℂ}
    (hz:((criticalIter d c)^[t]) z∈K)(hy:y∈K) :
    ∃v∈connectedComponentIn (((criticalIter d c)^[t]) ⁻¹' K) z,((criticalIter d c)^[t]) v=y := by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let X:=F⁻¹' K
  have hF:Continuous F:=return_continuous d c t
  have hX:IsCompact X:=Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hF) (iterate_preimage_bounded hd c t hK.isBounded)
  haveI:CompactSpace X:=isCompact_iff_compactSpace.1 hX
  haveI:PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.1 hConn
  let f:X→K:=K.restrictPreimage F
  have hf:Continuous f:=(hF.comp continuous_subtype_val).subtype_mk _
  have hFo:IsOpenMap f:=(iterate_isOpenMap hd c t).restrictPreimage K
  have hFinite(y:K):(f⁻¹' {y}).Finite:=by
    have h:=actual_iterate_finite_fiber hd c t y.1
    exact (h.preimage Subtype.val_injective.injOn).subset fun w hw=>congrArg Subtype.val (mem_singleton_iff.1 hw)
  let z':X:=⟨z,hz⟩
  obtain ⟨v,hv,hvEq⟩:=compact_open_component_onto hf hFo hFinite z' ⟨y,hy⟩
  refine ⟨v,?_,congrArg Subtype.val hvEq⟩
  rw [connectedComponentIn_eq_image (show z∈X from hz)]
  exact ⟨v,hv,rfl⟩


/-- The actual intermediate compact inverse component is nontrivial:
proper polynomial maps it onto the entire nontrivial target. -/
theorem actual_inverse_component_nontrivial {d t:ℕ}(hd:2≤d)(c:ℂ)
    {B:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B)(hBn:B.Nontrivial){x:ℂ}
    (hx:((criticalIter d c)^[t]) x∈B):
    (connectedComponentIn (((criticalIter d c)^[t]) ⁻¹'B) x).Nontrivial:=by
  obtain ⟨u,hu,v,hv,huv⟩:=hBn
  obtain ⟨a,ha,haF⟩:=actual_inverse_component_contains_every_mark hd c t hB hBc hx hu
  obtain ⟨b,hb,hbF⟩:=actual_inverse_component_contains_every_mark hd c t hB hBc hx hv
  exact ⟨a,ha,b,hb,fun he=>huv (haF.symm.trans ((congrArg ((criticalIter d c)^[t]) he).trans hbF))⟩

/-- Genuine regular fiber composition through the actual intermediate
compact component. The d or 1 factor is the exact physical local
component degree, as deduced from its critical-value membership. -/
theorem actual_fine_degree_step {d:ℕ}(hd:2≤d)(c:ℂ)(t:ℕ)
    {B:Set ℂ}(hB:IsCompact B)(hBc:IsConnected B)(hBf:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    {x w:ℂ}(hx:((criticalIter d c)^[t+1]) x∈B)(hw:w∈B)
    (hwcv:w∉criticalValueSet d c (t+1)):
    let F:=criticalIter d c
    let C:=connectedComponentIn ((F^[t]) ⁻¹'B) (F x)
    let A:=connectedComponentIn ((F^[t+1]) ⁻¹'B) x
    {z:ℂ|z∈A∧(F^[t+1]) z=w}.ncard=(if c∈C then d else 1)*{v:ℂ|v∈C∧(F^[t]) v=w}.ncard:=by
  classical
  let F:=criticalIter d c
  let C:=connectedComponentIn ((F^[t]) ⁻¹'B) (F x)
  let A:=connectedComponentIn ((F^[t+1]) ⁻¹'B) x
  have hFx:(F^[t]) (F x)∈B:=by rwa [←iterate_succ_apply]
  have hFC:F x∈C:=mem_connectedComponentIn hFx
  have hEq:A=connectedComponentIn (F ⁻¹'C) x:=by
    change connectedComponentIn ((F^[t+1]) ⁻¹'B) x=_
    rw [iterate_succ]
    exact actual_inverse_component_compose (show Continuous F by simpa using return_continuous d c 1) hFx
  obtain ⟨hC,hCc,hCf⟩:=actual_inverse_component_compact_full hd c hB hBf hFx
  have hCn:=actual_inverse_component_nontrivial hd c hB hBc.isPreconnected hBn hFx
  let I:={v:ℂ|v∈C∧(F^[t]) v=w}
  let J(v:I):={z:ℂ|z∈A∧F z=v.1}
  let S:={z:ℂ|z∈A∧(F^[t+1]) z=w}
  have hIfin:I.Finite:=(actual_iterate_finite_fiber hd c t w).subset fun _ hz=>hz.2
  letI:Finite I:=hIfin.to_subtype
  letI:Fintype I:=Fintype.ofFinite _
  have hJfin(v:I):(J v).Finite:=(actual_iterate_finite_fiber hd c 1 v.1).subset (fun _ hz=>by simpa using hz.2)
  letI(v:I):Finite (J v):=(hJfin v).to_subtype
  have hSfin:S.Finite:=(actual_iterate_finite_fiber hd c (t+1) w).subset fun _ hz=>hz.2
  have hMap:MapsTo F A C:=fun z hz=>(connectedComponentIn_subset (F ⁻¹' C) x) (hEq ▸ hz)
  let e:S≃Σv:I,J v:=
    { toFun:=fun z=>⟨⟨F z.1,hMap z.2.1,by rw [←iterate_succ_apply];exact z.2.2⟩,⟨z.1,z.2.1,rfl⟩⟩
      invFun:=fun z=>⟨z.2.1,z.2.2.1,by rw [iterate_succ_apply,z.2.2.2];exact z.1.2.2⟩
      left_inv:=fun _=>rfl
      right_inv:=by rintro ⟨⟨v,hv,hvw⟩,⟨z,hz,hzv⟩⟩;simp only at hzv;subst v;rfl }
  have hJcard(v:I):Nat.card (J v)=(if c∈C then d else 1):=by
    have hvne:v.1≠c:=by
      intro hv
      have hh:(F^[t+1]) 0=w:=by
        rw [iterate_succ_apply,show F 0=c from criticalIter_zero (by omega) c,←hv]
        exact v.2.2
      exact hwcv ⟨t+1,⟨Nat.succ_pos _,le_rfl⟩,hh⟩
    have hLocal:=actual_one_step_fine_island_degree hd c hC hCc hCf hCn hFC v.2.1 hvne
    change {z:ℂ|z∈A∧F z=v.1}.ncard=_
    rw [hEq]
    exact hLocal
  change Nat.card S=(if c∈C then d else 1)*Nat.card I
  calc
    Nat.card S=Nat.card (Σv:I,J v):=Nat.card_congr e
    _=∑v:I,Nat.card (J v):=Nat.card_sigma
    _=∑ _v:I,(if c∈C then d else 1):=by simp only [hJcard]
    _=(if c∈C then d else 1)*Nat.card I:=by
      rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.mul_comm]
      simp

/-- Number of true visits to the critical-value periodic flower in
an actual forward cycle; counts the target of each one-step map. -/
def criticalVisits {ι:Type*}[DecidableEq ι](σ:ι≃ι)(i₀:ι):ℕ→ι→ℕ
  | 0,_=>0
  | t+1,i=>(if σ i=i₀ then 1 else 0)+criticalVisits σ i₀ t (σ i)

/-- Every actual periodic fine inverse component has precisely the
critical-visit power d^v of regular sheets at the target dividing mark.
The count is independent of the actual absolute polynomial period. -/
theorem actual_periodic_fine_return_degree {ι:Type*}[DecidableEq ι][Fintype ι]
    {d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:ι}(hc:c∈B i₀):
    ∀t i x w,x∈B i→w∈B (((σ:ι→ι)^[t]) i)→w∉criticalValueSet d c t→
      let A:=connectedComponentIn (((criticalIter d c)^[t]) ⁻¹'B (((σ:ι→ι)^[t]) i)) x
      {z:ℂ|z∈A∧((criticalIter d c)^[t]) z=w}.ncard=d^(criticalVisits σ i₀ t i):=by
  classical
  let F:=criticalIter d c
  intro t
  induction t with
  | zero=>
    intro i x w hx hw _
    have he:connectedComponentIn ((F^[0]) ⁻¹'B (((σ:ι→ι)^[0]) i)) x=B i:=by
      simp only [iterate_zero,id_eq,preimage_id]
      exact (connectedComponentIn_subset _ _).antisymm ((hBconn i).isPreconnected.subset_connectedComponentIn hx subset_rfl)
    change {z:ℂ|z∈connectedComponentIn ((F^[0]) ⁻¹'B (((σ:ι→ι)^[0]) i)) x∧(F^[0]) z=w}.ncard=_
    have hw0:w∈B i:=by simpa using hw
    rw [he,show {z:ℂ|z∈B i∧(F^[0]) z=w}={w} by ext z;simp only [mem_setOf_eq,iterate_zero,id_eq,mem_singleton_iff];exact ⟨And.right,fun hz=>⟨hz ▸ hw0,hz⟩⟩,ncard_singleton]
    simp [criticalVisits]
  | succ t ih=>
    intro i x w hx hw hwcv
    have hxF:F x∈B (σ i):=hF i hx
    have hσ:((σ:ι→ι)^[t+1]) i=((σ:ι→ι)^[t]) (σ i):=iterate_succ_apply _ _ _
    have hw':w∈B (((σ:ι→ι)^[t]) (σ i)):=hσ ▸ hw
    have hxt:(F^[t+1]) x∈B (((σ:ι→ι)^[t+1]) i):=actual_cycle_iterate_maps σ B hF _ _ hx
    have hwcv':w∉criticalValueSet d c t:=fun h=>hwcv (by
      obtain ⟨a,ha,rfl⟩:=h
      exact ⟨a,⟨ha.1,ha.2.trans (Nat.le_succ _)⟩,rfl⟩)
    let C:=connectedComponentIn ((F^[t]) ⁻¹'B (((σ:ι→ι)^[t]) (σ i))) (F x)
    have hCrit:c∈C↔σ i=i₀:=actual_periodic_island_critical_iff σ B (fun j=>(hBconn j).isPreconnected) hBd hF t (σ i) i₀ hxF hc
    have hCard:=ih (σ i) (F x) w hxF hw' hwcv'
    have hStep:=actual_fine_degree_step hd c t (hBc _) (hBconn _) (hBf _) (hBn _) hxt hw hwcv
    change {z:ℂ|z∈connectedComponentIn ((F^[t+1]) ⁻¹'B (((σ:ι→ι)^[t+1]) i)) x∧(F^[t+1]) z=w}.ncard=_
    rw [hStep,hσ]
    change (if c∈C then d else 1)*{v:ℂ|v∈C∧(F^[t]) v=w}.ncard=_
    rw [hCard,criticalVisits,pow_add]
    by_cases he:σ i=i₀
    · simp [he,hCrit.mpr he]
    · have hNC:c∉C:=fun h=>he (hCrit.mp h)
      simp [he,hNC]

end GeneralMultibrot.ActualFineIslandReturnDegree
