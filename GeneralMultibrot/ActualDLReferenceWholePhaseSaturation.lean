/- The full actual old phase contains exactly its own selected
child flower and exactly the whole selected inverse component
of that flower in the inverse level-n flower union. All actual
positive critical values in the phase belong to that child
flower; use the genuine pruned connected inverse theorem.
This supplies an entire full open neighborhood of the phase,
free of every other original and inflated island. -/
module
public import GeneralMultibrot.ActualDLStateHostMaterial
public import GeneralMultibrot.ActualDLPhysicalFatComponents
public import GeneralMultibrot.ActualDLPrunedInverseConnected
public import GeneralMultibrot.ActualPhaseAFlowerAnnulus
public import GeneralMultibrot.ActualALPeriodicPetalMaps
public import GeneralMultibrot.CanonicalActualFineIslandFamily

@[expose] public section
open Set Function Topology Complex Bornology
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
open GeneralMultibrot.ActualALPeriodicPetalMaps
open GeneralMultibrot.ActualDLStateHostMaterial GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLAllInversePetals GeneralMultibrot.ActualDLPrunedInverseConnected
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualFineIslandLocalDegree
open GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2300000

/-- Every physical positive critical iterate is in the actual
union of periodic flowers. The positive indexing is exact,
including the wrap into the critical zero phase. -/
theorem actual_positive_critical_in_flower_union {d p q:ℕ}{c:ℂ}
    (hp:0<p)(hq:0<q)(L:LittleReturn d c (p*q))(O:ReturnGeom L)(hd:2 ≤ d)
    (r:ℕ)(hr:0<r):
    criticalOrbit d c r∈⋃i:Fin p,actualFlower L i:=by
  let f:=criticalIter d c
  have hpq:0<p*q:=Nat.mul_pos hp hq
  let z:ℕ:=(r-1)%(p*q)
  let i:Fin p:=⟨z%p,Nat.mod_lt _ hp⟩
  let j:Fin q:=⟨z/p,(Nat.div_lt_iff_lt_mul hp).2 (by simpa only [Nat.mul_comm] using Nat.mod_lt (r-1) hpq)⟩
  let u:ℕ:=(r-1)/(p*q)
  have hZ:j.val*p+i.val=z:=by dsimp [j,i];simpa only [Nat.mul_comm] using Nat.div_add_mod z p
  have hrEq:r=(j.val*p+i.val+1)+(p*q)*u:=by
    rw [hZ]
    have h:=Nat.mod_add_div (r-1) (p*q)
    change z+(p*q)*u=r-1 at h
    omega
  have hRet:=actual_return_image_little_fill hd L O.Ueq O.Vconn O.Vbounded O.zero
  have hU:f^[(p*q)*u] 0∈littleFill L:=by
    rw [←actual_return_cycle_image L hRet u]
    exact mem_image_of_mem _ O.zero
  apply mem_iUnion.2
  refine ⟨i,mem_iUnion.2 ⟨j,f^[(p*q)*u] 0,hU,?_⟩⟩
  change f^[j.val*p+i.val+1] (f^[(p*q)*u] 0)=f^[r] 0
  rw [←iterate_add_apply,←hrEq]

/-- The entire literal old physical phase meets no other level
flower. Its selected full inflated child bush is exactly the
whole phase intersection of the full global preimage. -/
theorem actual_state_whole_phase_preimage_saturation {d p q m:ℕ}(hd:2 ≤ d)(hq:2 ≤ q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    {H:ℝ}(hH:0<H){X:Set ℂ}
    (L:LittleReturn d c p)(M:LittleReturn d c (p*q))(O:ReturnGeom L)(G:ReturnGeom M)
    (S:CellSystem hd c H L X)
    (N:CellSystem hd c H M (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill M⊆littleFill L)(i:Fin p)(hm:p∣m)
    {x:ℂ}(hx:x∈actualFlower M i):
    let K:=(criticalIter d c)^[i.val+1] ''littleFill L
    let B:=fun j:Fin p=>actualFlower M j
    let E:=⋃j,B j
    let F:=(criticalIter d c)^[m]
    let T:=connectedComponentIn (F⁻¹'B i) x
    (IsCompact K ∧ IsPreconnected K ∧ IsPreconnected Kᶜ ∧ K.Nontrivial)∧
      K∩E=B i ∧ K∩F⁻¹'E=T ∧ B i⊆T∧
      (∀j,j≠i → Disjoint K (B j))∧
      (IsCompact T ∧ IsConnected T ∧ IsPreconnected Tᶜ ∧ T.Nontrivial):=by
  classical
  let f:=criticalIter d c
  let K:=f^[i.val+1] ''littleFill L
  let B:=fun j:Fin p=>actualFlower M j
  let E:=⋃j,B j
  let F:=f^[m]
  let T:=connectedComponentIn (F⁻¹'B i) x
  have hp:0<p:=hy.1
  obtain ⟨s,hs⟩:=hm
  have hGeo(j:Fin p):=actual_state_next_flowers hd hq hc hy hH L M O G S N hSub j
  have hFull(j:Fin p):=actual_state_next_flower_full hd hq hc hy L M O G S N hSub j
  have hKG:IsCompact K ∧ IsPreconnected K ∧ IsPreconnected Kᶜ ∧ K.Nontrivial:=by
    have hMod:K=(criticalIter d c)^[(i.val+1)%p] ''littleFill L:=actual_little_phase_image_mod hd L O.Ueq O.Vconn O.Vbounded O.zero (i.val+1)
    rw [hMod]
    exact actual_little_petal_all_geometry hd hp (Nat.mod_lt _ hp) L O
  have hBK:B i⊆K:=(hGeo i).2.2.2.1
  have hBGeom:IsCompact (B i) ∧ IsConnected (B i) ∧ IsPreconnected (B i)ᶜ ∧ (B i).Nontrivial:=
    ⟨(hGeo i).1,⟨(hFull i).2.nonempty,(hGeo i).2.1⟩,(hFull i).1,(hFull i).2⟩
  have hDis:∀j:Fin p,j≠i → Disjoint K (B j):=by
    intro j hji
    refine disjoint_left.2 ?_
    intro z hz hzj
    have hNot:z∉X:=fun he=>disjoint_left.1 (hGeo j).2.2.2.2.1 hzj he
    have hNe:z≠f^[i.val] S.y:=by
      intro he
      exact hNot (he.symm ▸ (show f^[i.val] S.y∈X from by
        have h:(f^[i.val] S.y)∈X∩K:=(S.contact i).symm ▸ mem_singleton _
        exact h.1))
    have hzH:=actual_state_punctured_phase_in_host hd hc hH L S i ⟨hz,hNe⟩
    exact disjoint_left.1 (S.disjoint hji.symm) hzH ((hGeo j).2.2.2.2.2.2 hzj)
  have hInt:K∩E=B i:=by
    apply subset_antisymm
    · rintro z ⟨hz,hzE⟩
      obtain ⟨j,hj⟩:=mem_iUnion.1 hzE
      by_cases he:j=i
      · exact he ▸ hj
      · exact False.elim (disjoint_left.1 (hDis j he) hz hj)
    · exact fun z hz=>⟨hBK hz,mem_iUnion.2 ⟨i,hz⟩⟩
  have hRet:=actual_return_image_little_fill hd L O.Ueq O.Vconn O.Vbounded O.zero
  have hLK:=actual_little_fill_geometry hd hp L O.Ueq O.Vbounded O.Vfull O.skip O.zero
  have hKRet:f^[i.val+1+m] ''littleFill L=K:=by
    rw [hs,iterate_add,image_comp,actual_return_cycle_image L hRet s]
  have hOld:K=connectedComponentIn (F⁻¹'K) x:=by
    have h:=actual_periodic_little_phase_iterated_component hd hp L hLK.2.1 hRet m (i.val+1) x (hBK hx)
    rwa [hKRet] at h
  have hFK:MapsTo F K K:=by
    intro z hz
    rw [hOld] at hz
    exact connectedComponentIn_subset (F⁻¹'K) x hz
  have hFB:MapsTo F (B i) (B i):=by
    dsimp [F]
    rw [hs,iterate_mul]
    exact ((hGeo i).2.2.2.2.2.1).iterate _
  have hCV:K∩criticalValueSet d c m⊆B i:=by
    intro z hz
    obtain ⟨r,hr,rfl⟩:=hz.2
    exact hInt ▸ ⟨hz.1,actual_positive_critical_in_flower_union hp (by omega:q>0) M G hd r hr.1⟩
  obtain ⟨hWC,hWc,hWf,hWn,hWF,hWcomp⟩:=actual_pruned_inverse_connected hd hKG.1
    ⟨hKG.2.2.2.nonempty,hKG.2.1⟩ hKG.2.2.1 hKG.2.2.2 hBGeom.1 hBGeom.2.1
    hBGeom.2.2.1 hBGeom.2.2.2 hBK hCV (hFK (hBK hx)) hOld
  have hW:T=K∩F⁻¹'B i:=(hWcomp x ⟨hBK hx,hFB hx⟩).symm
  have hEq:K∩F⁻¹'E=T:=by
    rw [hW]
    apply subset_antisymm
    · intro z hz
      exact ⟨hz.1,hInt ▸ ⟨hFK hz.1,hz.2⟩⟩
    · exact fun z hz=>⟨hz.1,mem_iUnion.2 ⟨i,hz.2⟩⟩
  have hBT:B i⊆T:=fun z hz=>hW.symm ▸ ⟨hBK hz,hFB hz⟩
  have hTG:IsCompact T ∧ IsConnected T ∧ IsPreconnected Tᶜ ∧ T.Nontrivial:=by rw [hW];exact ⟨hWC,hWc,hWf,hWn⟩
  exact ⟨hKG,hInt,hEq,hBT,hDis,hTG⟩

end GeneralMultibrot.ActualDLRealAttachment
