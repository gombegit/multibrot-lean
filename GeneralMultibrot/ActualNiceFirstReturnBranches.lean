/-
True first-return domains to an actual nice full bounded open set.
Every intermediate image avoids the closure of the target (unless
initial or returning); source lies inside target. Proper univalent
off-central branches and exact degree-d central branch follow.
Compact containment of the central branch is deliberately not assumed
or asserted: that is a further primitive geometry issue.
-/
module
public import GeneralMultibrot.ActualFirstHitCriticalBranch
public import GeneralMultibrot.ActualLittlePhaseHomeomorph

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualValuePhaseRawCore GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualFirstHitCriticalBranch GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualNiceFirstReturnBranches
set_option maxHeartbeats 3300000

/-- A preconnected set avoiding the boundary of an open domain
lies wholly inside it or wholly outside its closure. -/
theorem preconnected_avoids_frontier_side {V W:Set ℂ} (hVo:IsOpen V)
    (hW:IsPreconnected W) (hDis:Disjoint W (frontier V)):
    W⊆V∨W⊆(closure V)ᶜ:=by
  have hCov:W⊆V∪(closure V)ᶜ:=by
    intro z hz
    by_cases h:z∈V
    · exact Or.inl h
    · right
      intro hcl
      have he:z∈frontier V:=by rw [hVo.frontier_eq];exact ⟨hcl,h⟩
      exact disjoint_left.1 hDis hz he
  have hEmpty:W∩(V∩(closure V)ᶜ)=∅:=by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz,hV,hVc⟩
    exact hVc (subset_closure hV)
  exact (isPreconnected_iff_subset_of_disjoint.mp hW) V (closure V)ᶜ hVo isClosed_closure.isOpen_compl hCov hEmpty

/-- A genuine first-return component of a nice open bounded set.
Every z in the component has the same true first return time r,
because connected intermediate images cannot cross the nice boundary. -/
theorem actual_nice_first_return_component {d r:ℕ} (hd:2≤d) (hr:0<r) (c:ℂ)
    {V:Set ℂ} (hVo:IsOpen V) (hVb:Bornology.IsBounded V)
    (hNice:∀k:ℕ,Disjoint ((criticalIter d c)^[k] '' frontier V) V)
    {a:ℂ} (ha:a∈V) (hRet:(criticalIter d c)^[r] a∈V)
    (hFirst:∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] a∉V):
    let U:=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) a
    U⊆V∧(∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] '' U⊆(closure V)ᶜ) :=by
  let f:=criticalIter d c
  let U:=connectedComponentIn (f^[r] ⁻¹' V) a
  have haU:a∈U:=mem_connectedComponentIn hRet
  have hStep(i:ℕ)(hi:i≤r):Disjoint (f^[i] '' U) (frontier V):=by
    apply disjoint_left.2
    rintro z ⟨w,hw,rfl⟩ hz
    have hwV:f^[r] w∈V:=(connectedComponentIn_subset _ _ : U⊆f^[r] ⁻¹' V) hw
    have hIn:f^[r-i] (f^[i] w)∈f^[r-i] '' frontier V:=mem_image_of_mem _ hz
    rw [←iterate_add_apply,Nat.sub_add_cancel hi] at hIn
    exact disjoint_left.1 (hNice (r-i)) hIn hwV
  have hSide(i:ℕ)(hi:i≤r):(f^[i] '' U)⊆V∨(f^[i] '' U)⊆(closure V)ᶜ:=
    preconnected_avoids_frontier_side hVo (isPreconnected_connectedComponentIn.image _ (return_continuous d c i).continuousOn)
      (hStep i hi)
  have hInside:U⊆V:=by
    have e:=hSide 0 (Nat.zero_le _)
    simp only [iterate_zero,id_eq,image_id] at e
    exact e.resolve_right (fun h=>h haU (subset_closure ha))
  refine ⟨hInside,?_⟩
  intro i hi hir
  exact (hSide i hir.le).resolve_left (fun h=>hFirst i hi hir (h (mem_image_of_mem _ haU)))

/-- Actual nice full-target first-return branch is proper and onto.
If it does not contain zero it is a true univalent branch. -/
theorem actual_nice_first_return_noncentral {d r:ℕ} (hd:2≤d) (hr:0<r) (c:ℂ)
    {V:Set ℂ} (hVo:IsOpen V) (hVc:IsPreconnected V) (hVb:Bornology.IsBounded V)
    (hVf:IsPreconnected Vᶜ) (h0:(0:ℂ)∈V)
    (hNice:∀k:ℕ,Disjoint ((criticalIter d c)^[k] '' frontier V) V)
    {a:ℂ} (ha:a∈V) (hRet:(criticalIter d c)^[r] a∈V)
    (hFirst:∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] a∉V):
    let U:=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) a
    U⊆V∧IsOpen U∧IsPreconnected U∧IsPreconnected Uᶜ∧Bornology.IsBounded U∧
      ((criticalIter d c)^[r] '' U=V)∧
      (∀D:Set ℂ,IsCompact D→D⊆V→IsCompact (U∩((criticalIter d c)^[r]) ⁻¹' D))∧
      (0∉U→BijOn ((criticalIter d c)^[r]) U V):=by
  let f:=criticalIter d c
  let U:=connectedComponentIn (f^[r] ⁻¹' V) a
  obtain ⟨hNest,hAvoid⟩:=actual_nice_first_return_component hd hr c hVo hVb hNice ha hRet hFirst
  have hUo:IsOpen U:=(hVo.preimage (return_continuous d c r)).connectedComponentIn
  have hUc:IsPreconnected U:=isPreconnected_connectedComponentIn
  have hUf:IsPreconnected Uᶜ:=actual_return_source_full hd hVo hVb hVf
  have hUb:Bornology.IsBounded U:=hVb.subset hNest
  have hImage:f^[r] '' U=V:=by
    have e:=phase_image_component (n:=r) (i:=r) hd c le_rfl hVo hVb hRet
    have he:connectedComponentIn V (f^[r] a)=V:=subset_antisymm (connectedComponentIn_subset _ _)
      (hVc.subset_connectedComponentIn hRet subset_rfl)
    simpa only [U,f,Nat.sub_self,iterate_zero,id_eq,preimage_id,he] using e
  have hProper(D:Set ℂ)(hD:IsCompact D)(hDV:D⊆V):IsCompact (U∩f^[r] ⁻¹' D):=component_preimage_compact hd c hVo hVb hD hDV
  refine ⟨hNest,hUo,hUc,hUf,hUb,hImage,hProper,?_⟩
  intro hNon
  have hSkip:∀ z∈U,∀i < r,f^[i] z≠0:=by
    intro z hz i hir
    by_cases hi:i=0
    · subst i
      simpa using (fun he:z=0=>hNon (he ▸ hz))
    · intro he
      have hIn:f^[i] z∈(closure V)ᶜ:=hAvoid i (Nat.pos_of_ne_zero hi) hir (mem_image_of_mem _ hz)
      exact hIn (he.symm ▸ subset_closure h0)
  refine ⟨(fun z hz=>hImage ▸ mem_image_of_mem _ hz),actual_full_noncritical_iterate_inj hd c hVo hVb hVf hRet hSkip,?_⟩
  intro y hy
  have hY:y∈f^[r] '' U:=hImage.symm ▸ hy
  exact hY

/-- Actual central first-return branch at zero, proper degree d.
Compact containment requires a further geometric argument; the
present theorem does not replace that argument. -/
theorem actual_nice_central_first_return {d r:ℕ} (hd:2≤d) (hr:0<r) (c:ℂ)
    {V:Set ℂ} (hVo:IsOpen V) (hVc:IsPreconnected V) (hVb:Bornology.IsBounded V) (hVf:IsPreconnected Vᶜ)
    (h0:(0:ℂ)∈V) (hNice:∀k:ℕ,Disjoint ((criticalIter d c)^[k] '' frontier V) V)
    (hRet:criticalOrbit d c r∈V) (hFirst:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉V):
    let U:=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' V) 0
    U⊆V∧((criticalIter d c)^[r] '' U=V)∧
      (∀D:Set ℂ,IsCompact D→D⊆V→IsCompact (U∩((criticalIter d c)^[r]) ⁻¹' D))∧
      (∀z∈U,cycleMultiplier d c z r=0↔z=0)∧
      (∀w∈V,w≠criticalOrbit d c r→Nat.card {z:ℂ//z∈U∧(criticalIter d c)^[r] z=w}=d):=by
  have h:=actual_nice_first_return_component hd hr c hVo hVb hNice h0 hRet hFirst
  obtain ⟨hUo,hUc,hUb,h0U,hImage,hSkip,hProper,hCrit,hUnique,hDegree⟩:=
    actual_first_hit_critical_branch hd hr c hVo hVc hVb hVf hRet hFirst
  exact ⟨h.1,hImage,hProper,hCrit,hDegree⟩

end GeneralMultibrot.ActualNiceFirstReturnBranches
