/-
Construct the genuine marked common-hole cycle diagram directly from
an actual primitive polynomial-like return. No periodic center model,
a priori collar bound, or assumed component widths enter this result.
-/
module
public import GeneralMultibrot.PrimitiveActualCycleDiagram
public import GeneralMultibrot.ActualLittleFillProperties
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
public import GeneralMultibrot.ActualFineIslandLocalDegree
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.UnboundedEquipotentialRiemann
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualFineIslandLocalDegree
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualCycleDiagram
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualPrimitiveCycleNeighborhoods
set_option maxHeartbeats 3500000

lemma phase_val {p:ℕ}[NeZero p](i:ZMod p):(phase i).val=i.val:=by
  cases p with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ p => rfl

lemma finEquiv_val {p:ℕ}[NeZero p](i:Fin p):((ZMod.finEquiv p) i).val=i.val:=by
  cases p with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ p => rfl

lemma next_val {p:ℕ}[NeZero p](hp:2≤p)(i:Fin p):(next i).val=(i.val+1)%p:=by
  unfold next
  rw [phase_val,ZMod.val_add,finEquiv_val,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1<p by omega)]

/-- A common genuine neighborhood system for disjoint compact full
physical phase continua. The neighborhoods are independently smoothed
inside every pairwise separating open set. -/
theorem actual_disjoint_full_neighborhoods {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (hU:IsOpen U)(hK:∀i,IsCompact (K i))(hConn:∀i,IsPreconnected (K i))
    (hFull:∀i,IsPreconnected (K i)ᶜ)(hNon:∀i,(K i).Nontrivial)
    (hSub:∀i,K i⊆U)(hDis:∀i j,i≠j→Disjoint (K i) (K j)):
    ∃V:Fin p→Set ℂ,(∀i,IsOpen (V i))∧(∀i,IsPreconnected (V i))∧
      (∀i,IsBounded (V i))∧(∀i,IsPreconnected (V i)ᶜ)∧(∀i,K i⊆V i)∧
      (∀i,V i⊆U)∧(∀i j,i≠j→Disjoint (V i) (V j)):=by
  classical
  have hs (i j:Fin p):∃A B:Set ℂ,IsOpen A∧IsOpen B∧K i⊆A∧K j⊆B∧(i≠j→Disjoint A B):=by
    by_cases h:i=j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun h' =>False.elim (h' h)⟩
    · obtain ⟨A,B,hA,hB,hKA,hKB,hAB⟩:=normal_separation (hK i).isClosed (hK j).isClosed (hDis i j h)
      exact ⟨A,B,hA,hB,hKA,hKB,fun _=>hAB⟩
  choose A B hA hB hKA hKB hAB using hs
  let O:=fun i:Fin p=>U∩((⋂j,A i j)∩(⋂j,B j i))
  have hO(i:Fin p):IsOpen (O i):=hU.inter ((isOpen_iInter_of_finite (hA i)).inter (isOpen_iInter_of_finite (fun j=>hB j i)))
  have hKO(i:Fin p):K i⊆O i:=fun z hz=>⟨hSub i hz,mem_iInter.2 fun j=>hKA i j hz,mem_iInter.2 fun j=>hKB j i hz⟩
  have hOD(i j:Fin p)(h:i≠j):Disjoint (O i) (O j):=
    (hAB i j h).mono (fun z hz=>mem_iInter.1 hz.2.1 j) (fun z hz=>mem_iInter.1 hz.2.2 i)
  choose V hVo hVc hVb hVf hKV hVO using fun i=>actual_connected_full_neighborhood (hK i) (hConn i) (hFull i) (hNon i) (hO i) (hKO i)
  exact ⟨V,hVo,hVc,hVb,hVf,hKV,fun i=>(hVO i).trans inter_subset_left,
    fun i j h=>(hOD i j h).mono (hVO i) (hVO j)⟩

/-- Actual forward phases of a connected primitive little fill give
precisely the physical return-component neighborhoods for the
canonical measured width diagram, for arbitrary degree and period. -/
theorem actual_primitive_cycle_neighborhoods {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p)
    {c:ℂ}(hc:c∈multibrotSet d)(L:LittleReturn d c p)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[p])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ i : ℕ, 0 < i → i < p → (criticalIter d c)^[i] z ≠ 0)
    (h0:(0:ℂ)∈littleFill L)
    (hDis:∀i j:Fin p,i≠j→Disjoint ((criticalIter d c)^[i.val] ''littleFill L) ((criticalIter d c)^[j.val] ''littleFill L)):
    let O:={z:ℂ|greenPotential d c z<1}
    let K:=fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill L
    Nonempty (PolynomialPhaseNeighborhoods d p c O K) ∧ PhysicalHoles O K ∧
      IsBounded O∧IsSimplyConnected O∧(∀i,IsPreconnected (K i))∧(∀i,IsPreconnected (K i)ᶜ)∧(∀i,(K i).Nontrivial):=by
  classical
  let f:=criticalIter d c
  let A:=littleFill L
  let O:={z:ℂ|greenPotential d c z<1}
  let K:=fun i:Fin p=>f^[i.val] '' A
  let x:=fun i:Fin p=>f^[i.val] 0
  have hp0:0<p:=by omega
  obtain ⟨hAc,hAconn,hAf,hAn⟩:=actual_little_fill_geometry hd hp0 L hU hVb hVf hSkip h0
  have hRet: f^[p] '' A=A:=actual_return_image_little_fill hd L hU hVc hVb h0
  have hK(i:Fin p):IsCompact (K i):=hAc.image (return_continuous d c i.val)
  have hConn(i:Fin p):IsPreconnected (K i):=hAconn.image _ (return_continuous d c i.val).continuousOn
  have hx(i:Fin p):x i∈K i:=mem_image_of_mem _ h0
  have hZero:K (phase 0)=A:=by simp [K,phase_val]
  have hx0:x (phase 0)=0:=by simp [x,phase_val]
  have hBack (i:Fin p):f^[p-i.val] '' K i=A:=by
    dsimp [K]
    rw [image_image]
    change (f^[p-i.val] ∘ f^[i.val]) '' A=A
    rw [←iterate_add,Nat.sub_add_cancel i.isLt.le,hRet]
  have hFull(i:Fin p):IsPreconnected (K i)ᶜ:=by
    have he:K i=connectedComponentIn (f^[p-i.val] ⁻¹' A) (x i):=
      little_phase_component hd L hAconn i.isLt.le (hx i)
    rw [he]
    refine compact_preimage_component_full (return_continuous d c (p-i.val)) (iterate_isOpenMap hd c (p-i.val)) hAc hAf ?_
    rw [←he]
    exact (hK i).isBounded
  have hNon(i:Fin p):(K i).Nontrivial:=by
    apply nontrivial_of_image (f^[p-i.val]) (K i)
    rw [hBack]
    exact hAn
  obtain ⟨hOo,hOs,hOb⟩:=actual_green_sublevel_properties hd hc (show (0:ℝ)<1 by norm_num)
  have hSub(i:Fin p):K i⊆O:=by
    rintro z ⟨w,hw,rfl⟩
    change greenPotential d c (f^[i.val] w)<1
    have hzK:f^[i.val] w∈filledJuliaSet d c:=littleCycle_subset_filled hp0 L
      (mem_littleCycle.2 ⟨i.val,i.isLt,w,hw,rfl⟩)
    rw [greenPotential_zero_of_mem_filled hd hzK]
    exact zero_lt_one
  have hPre:f⁻¹' O⊆O:=by
    intro z hz
    change greenPotential d c (f z)<1 at hz
    rw [greenPotential_step d hd] at hz
    change greenPotential d c z<1
    have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    exact lt_of_le_of_lt (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 (greenPotential_nonneg d hd c z)) hz
  obtain ⟨V,hVo,hVconn,hVbd,hVfull,hKV,hVO,hVD⟩:=actual_disjoint_full_neighborhoods hOo hK hConn hFull hNon hSub hDis
  have hStep(i:Fin p):f '' K i=K (next i):=by
    change f '' (f^[i.val] '' A)=f^[(next i).val] '' A
    rw [image_image]
    change (f ∘ f^[i.val]) '' A=f^[(next i).val] '' A
    rw [←iterate_succ' f,next_val hp]
    by_cases hi:i.val+1<p
    · rw [Nat.mod_eq_of_lt hi]
    · have he:i.val+1=p:=by omega
      rw [Nat.succ_eq_add_one,he,Nat.mod_self,iterate_zero,image_id,hRet]
  have hXnext(i:Fin p):f (x i)∈V (next i):=hKV _ (hStep i ▸ mem_image_of_mem f (hx i))
  have hCrit:c∈K (next (phase 0)):=by
    rw [←hStep,hZero,←criticalIter_zero (show 0<d by omega) c]
    exact mem_image_of_mem _ h0
  have hCeq(i:Fin p):K i=connectedComponentIn (f⁻¹' V (next i)) (x i)∩f⁻¹' K (next i):=by
    let W:=connectedComponentIn (f⁻¹' V (next i)) (x i)
    have hW:K i⊆W:= (hConn i).subset_connectedComponentIn (hx i)
      (fun z hz=>hKV _ (hStep i ▸ mem_image_of_mem f hz))
    refine subset_antisymm (fun z hz=>⟨hW hz,hStep i ▸ mem_image_of_mem f hz⟩) ?_
    rintro z ⟨hzW,hzK⟩
    by_cases hi:i=phase 0
    · subst i
      rw [hZero]
      have hCritZ:f 0∈K (next (phase 0)):=by rwa [show f 0=c from criticalIter_zero (show 0<d by omega) c]
      have hShape:=actual_one_step_fine_island_shape hd c (hK _) ⟨(hNon _).nonempty,hConn _⟩ (hFull _) (hNon _) hCritZ
      have hPreConn:IsPreconnected (f⁻¹' K (next (phase 0))):=hShape.1 hCrit ▸ isPreconnected_connectedComponentIn
      have hPreSub:f⁻¹' K (next (phase 0))⊆f^[p] ⁻¹' A:=by
        intro y hy
        have hv:(next (phase (p:=p) 0)).val=1:=by rw [next_val hp,phase_val,ZMod.val_zero,zero_add,Nat.mod_eq_of_lt (show 1<p by omega)]
        have hT:f^[p-1] '' K (next (phase 0))=A:=by simpa only [hv] using hBack (next (phase 0))
        have ht:f^[p-1] (f y)∈A:=hT ▸ mem_image_of_mem _ hy
        rw [←iterate_succ_apply,show (p-1).succ=p by omega] at ht
        exact ht
      have hAeq:A=connectedComponentIn (f^[p] ⁻¹' A) 0:=by
        simpa using little_phase_component hd L hAconn (i:=0) (by omega:0≤p)
          (a:=0) (by simpa using h0)
      rw [hAeq]
      exact hPreConn.subset_connectedComponentIn hCritZ hPreSub hzK
    · have hcV:c∉V (next i):=by
        intro h
        exact disjoint_left.mp (hVD _ _ (fun he=>hi (next_inj he))) h (hKV _ hCrit)
      have hBij:=noncritical_component_bijective hd c (hVo _) (hVconn _) (hVbd _) (hVfull _) hcV (hXnext i)
      obtain ⟨w,hw,he⟩:f z∈f '' K i:= (hStep i).symm ▸ hzK
      exact (hBij.injOn hzW (hW hw) he.symm).symm ▸ hw
  have M:PolynomialPhaseNeighborhoods d p c O K:=⟨V,x,hVo,hVbd,hVfull,hVconn,hVO,hVD,hKV,hx,hCeq,hZero.symm ▸ h0,hPre⟩
  exact ⟨⟨M⟩,⟨hp,hOo,hK,hSub,hDis⟩,hOb,hOs,hConn,hFull,hNon⟩

end GeneralMultibrot.ActualPrimitiveCycleNeighborhoods
