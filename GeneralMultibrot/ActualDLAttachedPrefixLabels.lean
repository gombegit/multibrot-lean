/-
Private general-degree Multibrot, DL-bridge H4′. Actual attached
universal-cover collar component stays fixed through every
flower-trivial excursion, even infinitely many contacts.
The ideal initial endpoint is handled by its genuine open
collar tail, not treated as a point of the open surface.
-/
module
public import GeneralMultibrot.ActualDLCrossing
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
open Set Filter Topology Function unitInterval
noncomputable section
namespace GeneralMultibrot.ActualDLAttachedPrefixLabels
set_option maxHeartbeats 2000000

/-- A true compactly truncated flower-trivial excursion, whose
physical projection is homotopic rel its actual two endpoints to
a path in the actual base collar, has both lifted endpoints in
ONE connected component of the lifted collar. The projection
is a genuine covering; no global injectivity is claimed. -/
theorem actual_truncated_trivial_gap_collar {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    {p:X→Y}(hp:IsCoveringMap p)(α:C(I,X))(β:C(I,Y)){O:Set Y}
    (hβ:∀t,β t∈O)
    (hHom:(ContinuousMap.comp ⟨p,hp.continuous⟩ α).HomotopicRel β {0,1}) :
    α 1∈connectedComponentIn (p⁻¹' O) (α 0):=by
  let γ:C(I,Y):=ContinuousMap.comp ⟨p,hp.continuous⟩ α
  have hγ0:γ 0=p (α 0):=rfl
  have hβ0:β 0=p (α 0):=
    (hHom.some.eq_snd 0 (show (0:I)∈({0,1}:Set I) from Or.inl rfl)).symm.trans
      (hHom.some.eq_fst 0 (show (0:I)∈({0,1}:Set I) from Or.inl rfl))
  let L:=hp.liftPath β (α 0) hβ0
  have hL0:L 0=α 0:=hp.liftPath_zero β (α 0) hβ0
  have he:α=hp.liftPath γ (α 0) hγ0:=(hp.eq_liftPath_iff' hγ0).mpr ⟨rfl,rfl⟩
  have hL1:L 1=α 1:=by
    exact (hp.liftPath_apply_one_eq_of_homotopicRel hHom (α 0) hγ0 hβ0).symm.trans
      (congrArg (fun δ:C(I,X)=>δ 1) he.symm)
  have hMaps:range L⊆p⁻¹' O:=by
    rintro _ ⟨t,rfl⟩
    change p (L t)∈O
    rw [show p (L t)=β t from congrFun (hp.liftPath_lifts β (α 0) hβ0) t]
    exact hβ t
  exact (isPreconnected_range L.continuous).subset_connectedComponentIn ⟨0,hL0⟩ hMaps ⟨1,hL1⟩

/-- The complement of a chosen connected component inside an
actual open lifted collar is open in the actual source surface. -/
lemma actual_other_collar_components_open {X:Type*}[TopologicalSpace X][LocallyConnectedSpace X]
    {O:Set X}(hO:IsOpen O)(x:X):IsOpen (O\connectedComponentIn O x):=by
  refine isOpen_iff_mem_nhds.mpr fun y hy=>?_
  refine mem_of_superset ((hO.connectedComponentIn).mem_nhds (mem_connectedComponentIn hy.1)) ?_
  intro z hz
  refine ⟨connectedComponentIn_subset O y hz,?_⟩
  intro hzx
  have he:connectedComponentIn O x=connectedComponentIn O y:=
    (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hz).symm
  exact hy.2 (he.symm ▸ mem_connectedComponentIn hy.1)

/-- Actual compact contact set with all intervening genuine
gaps attached to one collar component at both ends. Every
contact has the initial attached collar label; there is NO
finite-excursion hypothesis. If two labels differ, their first
and last closed contact extrema exhibit a single conflicting gap. -/
theorem actual_compact_contact_same_collar {X:Type*}[TopologicalSpace X][LocallyConnectedSpace X]
    [T2Space X]{O:Set X}(hO:IsOpen O){a b:ℝ}(hab:a≤b)
    {C:Set ℝ}(hC:IsCompact C)(hSub:C⊆Icc a b)(ha:a∈C)
    {g:ℝ→X}(hg:ContinuousOn g (Icc a b))(hContact:∀t∈C,g t∈O)
    (hGap:∀s t:ℝ,s∈C→t∈C→s<t→(∀r∈Ioo s t,r∉C)→
      g t∈connectedComponentIn O (g s)):
    ∀t∈C,g t∈connectedComponentIn O (g a):=by
  let U:=connectedComponentIn O (g a)
  let V:=O\U
  have hUo:IsOpen U:=hO.connectedComponentIn
  have hVo:IsOpen V:=actual_other_collar_components_open hO _
  let L:=C∩g⁻¹'Vᶜ
  let R:=C∩g⁻¹'Uᶜ
  have hgC:ContinuousOn g C:=hg.mono hSub
  have hLC:IsClosed L:=hgC.preimage_isClosed_of_isClosed hC.isClosed hVo.isClosed_compl
  have hRC:IsClosed R:=hgC.preimage_isClosed_of_isClosed hC.isClosed hUo.isClosed_compl
  have hL(t:ℝ)(ht:t∈C):t∈L↔g t∈U:=by
    constructor
    · intro h
      by_contra hn; exact h.2 ⟨hContact t ht,hn⟩
    · intro h;exact ⟨ht,fun hu=>hu.2 h⟩
  have hR(t:ℝ)(ht:t∈C):t∈R↔g t∉U:=⟨fun h=>h.2,fun h=>⟨ht,h⟩⟩
  have haL:a∈L:=(hL a ha).2 (mem_connectedComponentIn (hContact a ha))
  intro t ht
  by_contra htU
  have htR:t∈R:=(hR t ht).2 htU
  let R₀:=R∩Iic t
  have hRc:IsCompact R₀:=hC.of_isClosed_subset (hRC.inter isClosed_Iic) (fun u hu=>hu.1.1)
  obtain ⟨v,hv,hvMin⟩:=hRc.exists_isLeast ⟨t,htR,le_rfl⟩
  have hvC:v∈C:=hv.1.1
  let L₀:=L∩Iic v
  have hLc:IsCompact L₀:=hC.of_isClosed_subset (hLC.inter isClosed_Iic) (fun u hu=>hu.1.1)
  obtain ⟨u,hu,huMax⟩:=hLc.exists_isGreatest ⟨a,haL,(hSub hvC).1⟩
  have huC:u∈C:=hu.1.1
  have huU:g u∈U:=(hL u huC).1 hu.1
  have hvU:g v∉U:=(hR v hvC).1 hv.1
  have huv:u<v:=lt_of_le_of_ne hu.2 (fun he=>hvU (he ▸ huU))
  have hNo:∀r∈Ioo u v,r∉C:=by
    intro r hr hrC
    by_cases hrU:g r∈U
    · exact hr.1.not_ge (huMax ⟨(hL r hrC).2 hrU,hr.2.le⟩)
    · exact hr.2.not_ge (hvMin ⟨(hR r hrC).2 hrU,hr.2.le.trans hv.2⟩)
  have hvG:=hGap u v huC hvC huv hNo
  have he:U=connectedComponentIn O (g u):=connectedComponentIn_eq huU
  rw [←he] at hvG
  exact hvU hvG

/-- An actual ideal prefix begins at its specified open lifted
collar. The first contact, if separated from the ideal endpoint,
is attached by the genuine truncated first-gap property; if
contact times accumulate at the ideal endpoint, one lies in the
initial collar already. All subsequent contacts stay attached,
without assuming a finite gap count or physical boundary landing. -/
theorem actual_ideal_prefix_same_collar {X:Type*}[TopologicalSpace X][LocallyConnectedSpace X][T2Space X]
    {O Z:Set X}(hO:IsOpen O)(hZ:IsClosed Z)(hZO:Z⊆O)
    {b:ℝ}(hb:0<b){g:ℝ→X}(hg:ContinuousOn g (Ioc 0 b))
    {x:X}(hx:x∈O)(hFinal:g b∈Z)
    (hStart:∃ε>0,∀t∈Ioo (0:ℝ) ε,g t∈connectedComponentIn O x)
    (hGap:∀s t:ℝ, (s∈Ioc 0 b) → (t∈Ioc 0 b) → (g s∈Z) → (g t∈Z) → s<t → (∀r∈Ioo s t,g r∉Z) →
      g t∈connectedComponentIn O (g s))
    (hFirst:∀t∈Ioc (0:ℝ) b,g t∈Z→(∀r∈Ioo (0:ℝ) t,g r∉Z)→
      g t∈connectedComponentIn O x):
    g b∈connectedComponentIn O x:=by
  obtain ⟨ε,hε,hIni⟩:=hStart
  have hContactStart:∃r∈Ioc (0:ℝ) b,g r∈Z∧g r∈connectedComponentIn O x:=by
    by_cases hNear:∃r∈Ioo (0:ℝ) (min ε b),g r∈Z
    · obtain ⟨r,hr,hR⟩:=hNear
      exact ⟨r,⟨hr.1,hr.2.le.trans (min_le_right _ _)⟩,hR,hIni r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩⟩
    · let a:=min ε b/2
      have ha:0<a:=half_pos (lt_min hε hb)
      have hab:a<b:=by dsimp [a];linarith [min_le_right ε b]
      have hJ:Icc a b⊆Ioc (0:ℝ) b:=fun t ht=>⟨ha.trans_le ht.1,ht.2⟩
      let C:=Icc a b∩g⁻¹'Z
      have hCc:IsCompact C:=isCompact_Icc.of_isClosed_subset
        ((hg.mono hJ).preimage_isClosed_of_isClosed isClosed_Icc hZ) inter_subset_left
      obtain ⟨r,hr,hrMin⟩:=hCc.exists_isLeast ⟨b,⟨hab.le,le_rfl⟩,hFinal⟩
      have hrP:r∈Ioc (0:ℝ) b:=hJ hr.1
      have hNo:∀t∈Ioo (0:ℝ) r,g t∉Z:=by
        intro t ht htZ
        by_cases hta:a≤t
        · exact ht.2.not_ge (hrMin ⟨⟨hta,ht.2.le.trans hrP.2⟩,htZ⟩)
        · exact hNear ⟨t,⟨ht.1,by dsimp [a] at hta;linarith [lt_min hε hb]⟩,htZ⟩
      exact ⟨r,hrP,hr.2,hFirst r hrP hr.2 hNo⟩
  obtain ⟨r,hr,hR,hRcomp⟩:=hContactStart
  have hJ:Icc r b⊆Ioc (0:ℝ) b:=fun t ht=>⟨hr.1.trans_le ht.1,ht.2⟩
  let C:=Icc r b∩g⁻¹'Z
  have hCc:IsCompact C:=isCompact_Icc.of_isClosed_subset
    ((hg.mono hJ).preimage_isClosed_of_isClosed isClosed_Icc hZ) inter_subset_left
  have hS:∀t∈C,g t∈O:=fun t ht=>hZO ht.2
  have hG:∀s t:ℝ,s∈C→t∈C→s<t→(∀u∈Ioo s t,u∉C)→
      g t∈connectedComponentIn O (g s):=by
    intro s t hs ht hst hNo
    refine hGap s t (hJ hs.1) (hJ ht.1) hs.2 ht.2 hst ?_
    intro u hu huZ
    exact hNo u hu ⟨⟨hs.1.1.trans hu.1.le,hu.2.le.trans ht.1.2⟩,huZ⟩
  have hB:=actual_compact_contact_same_collar hO hr.2 hCc inter_subset_left
    (show r∈C from ⟨⟨le_rfl,hr.2⟩,hR⟩) (hg.mono hJ) hS hG b
    (show b∈C from ⟨⟨hr.2,le_rfl⟩,hFinal⟩)
  exact (connectedComponentIn_eq hRcomp).symm ▸ hB

end GeneralMultibrot.ActualDLAttachedPrefixLabels
