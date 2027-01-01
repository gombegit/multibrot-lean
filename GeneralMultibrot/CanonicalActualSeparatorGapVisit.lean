/-
Private general-degree Multibrot AL S2 (visits). Actual compact
obstacle contact times carry locally constant side labels of a true
separating crosscut. If the endpoint flowers lie on opposite sides,
there exists an actual consecutive contact gap with endpoints on
opposite sides. Infinitely many short trivial excursions cause no
gap: the first opposite contact and last preceding contact are
chosen from compact real parameter sets. No finiteness of visits
or auxiliary crossing transversality is assumed.
-/
module
public import GeneralMultibrot.CanonicalFiniteEssentialGaps
public import GeneralMultibrot.ActualOldAttachmentTransport

@[expose] public section
open Set Filter Topology Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot
noncomputable section
namespace GeneralMultibrot.CanonicalActualSeparatorGapVisit
set_option maxHeartbeats 1000000

/-- Actual separator forces one genuine complete contact gap to
change sides, from closed contact times and their physical side
partition with no crossing at contacts themselves. -/
theorem actual_opposite_contact_gap {Y:Type*}[TopologicalSpace Y]
    (γ:C(I,Y)){Z U V:Set Y}(hZ:IsClosed Z)(hU:IsOpen U)(hV:IsOpen V)
    (hUV:Disjoint U V)(hCov:Z⊆U∪V)
    (h0:γ 0∈Z∩U)(h1:γ 1∈Z∩V):
    ∃st∈actualContactGaps (γ⁻¹'Z),γ st.1∈U∧γ st.2∈V:=by
  let C:=γ⁻¹'Z
  let A:=C∩γ⁻¹'U
  let B:=C∩γ⁻¹'V
  have hC:IsClosed C:=hZ.preimage γ.continuous
  have hAeq:A=C∩(γ⁻¹'V)ᶜ:=by
    ext t;constructor
    · exact fun h=>⟨h.1,fun hv=>disjoint_left.1 hUV h.2 hv⟩
    · intro h
      exact ⟨h.1,(hCov h.1).resolve_right h.2⟩
  have hBeq:B=C∩(γ⁻¹'U)ᶜ:=by
    ext t;constructor
    · exact fun h=>⟨h.1,fun hu=>disjoint_left.1 hUV hu h.2⟩
    · intro h
      exact ⟨h.1,(hCov h.1).resolve_left h.2⟩
  have hAc:IsClosed A:=hAeq.symm ▸ hC.inter (hV.preimage γ.continuous).isClosed_compl
  have hBc:IsClosed B:=hBeq.symm ▸ hC.inter (hU.preimage γ.continuous).isClosed_compl
  have hDis:Disjoint A B:=disjoint_left.2 fun t ht hu=>disjoint_left.1 hUV ht.2 hu.2
  have h0A:(0:I)∈A:=h0
  have h1B:(1:I)∈B:=h1
  obtain ⟨t,ht,hmin⟩:=hBc.isCompact.exists_isLeast ⟨1,h1B⟩
  let L:=A∩Iic t
  have hLc:IsClosed L:=hAc.inter isClosed_Iic
  have h0L:(0:I)∈L:=⟨h0A,show (0:I)≤t from t.2.1⟩
  obtain ⟨s,hs,hmax⟩:=hLc.isCompact.exists_isGreatest ⟨0,h0L⟩
  have hst:s<t:=lt_of_le_of_ne hs.2 (fun he=>disjoint_left.1 hDis hs.1 (he.symm ▸ ht))
  refine ⟨(s,t),⟨hs.1.1,ht.1,hst,?_⟩,hs.1.2,ht.2⟩
  intro u hu huC
  rcases hCov huC with huU|huV
  · have huL:u∈L:=⟨⟨huC,huU⟩,hu.2.le⟩
    have he:u≤s:=hmax huL
    exact (not_le_of_gt hu.1) he
  · have he:t≤u:=hmin ⟨huC,huV⟩
    exact (not_le_of_gt hu.2) he

/-- The actual completed dynamical ray pair, not a schematic
separator, forces a genuine actual island contact gap crossing
from its physical inward component to its physical outward one. -/
theorem actual_ray_pair_contact_gap {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d)
    {a b:ℝ}(hab:a<b)(hb1:b<a+1)
    (ha:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 x))
    (hb:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 x))
    {Z:Set ℂ}(hZ:IsClosed Z)(hNo:Disjoint Z (cut hd c x a b))(γ:C(I,ℂ))
    (h0:γ 0∈Z∩inside hd c x a b)(h1:γ 1∈Z∩outside hd c x a b):
    ∃st∈actualContactGaps (γ⁻¹'Z),γ st.1∈inside hd c x a b∧γ st.2∈outside hd c x a b:=by
  obtain ⟨hU,hV,hDis,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hab hb1 ha hb
  refine actual_opposite_contact_gap γ hZ hU hV hDis ?_ h0 h1
  intro z hz
  have h:z∈(cut hd c x a b)ᶜ:=fun he=>disjoint_left.1 hNo hz he
  have hCov':inside hd c x a b∪outside hd c x a b=(cut hd c x a b)ᶜ:=hCov
  rwa [hCov']

/-- Actual S2 after S1: a physical separator must be visited if
all genuine contact gaps have either both ends in one true fine
island or a genuine marked representative in one actual inverse
star disk, with endpoint island names preserved. Other true star
disks avoid the chosen separator; hence a representative in any
of them cannot connect the two physical sides. -/
theorem actual_separator_star_visit {Y:Type*}[TopologicalSpace Y]{ι κ:Type*}
    (K:ι→Set Y)(Δ:κ→Set Y){U V:Set Y}(hU:IsOpen U)(hV:IsOpen V)(hDis:Disjoint U V)
    (hKclosed:IsClosed (⋃i,K i))(hKside:∀i,K i⊆U∨K i⊆V)
    (x:κ)(hOther:∀y,y≠x→Δ y⊆U∪V)
    (γ:C(I,Y))(h0:γ 0∈(⋃i,K i)∩U)(h1:γ 1∈(⋃i,K i)∩V)
    (hType:∀st∈actualContactGaps (γ⁻¹'(⋃i,K i)),
      (∃i,γ st.1∈K i∧γ st.2∈K i)∨
      ∃y:κ,∃i j:ι,∃β:C(I,Y),γ st.1∈K i∧γ st.2∈K j∧
        β 0∈K i∧β 1∈K j∧(∀t∈Ioo (0:I) 1,β t∈Δ y)):
    ∃st∈actualContactGaps (γ⁻¹'(⋃i,K i)),
      ∃i j:ι,∃β:C(I,Y),γ st.1∈K i∧γ st.2∈K j∧
        β 0∈K i∧β 1∈K j∧(∀t∈Ioo (0:I) 1,β t∈Δ x):=by
  have hCov:(⋃i,K i)⊆U∪V:=by
    intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact (hKside i).elim (fun h=>Or.inl (h hi)) (fun h=>Or.inr (h hi))
  obtain ⟨st,hst,hstU,hstV⟩:=actual_opposite_contact_gap γ hKclosed hU hV hDis hCov h0 h1
  rcases hType st hst with ⟨i,hi,hj⟩|⟨y,i,j,β,hi,hj,hB0,hB1,hB⟩
  · rcases hKside i with h|h
    · exact (disjoint_left.1 hDis (h hj) hstV).elim
    · exact (disjoint_left.1 hDis hstU (h hi)).elim
  · have hBi:K i⊆U:=(hKside i).resolve_right (fun h=>disjoint_left.1 hDis hstU (h hi))
    have hBj:K j⊆V:=(hKside j).resolve_left (fun h=>disjoint_left.1 hDis (h hj) hstV)
    have hy:y=x:=by
      by_contra hne
      have hRan:range β⊆U∪V:=by
        rintro _ ⟨t,rfl⟩
        by_cases ht:t∈Ioo (0:I) 1
        · exact hOther y hne (hB t ht)
        · have he:t=0∨t=1:=by
            rcases eq_or_lt_of_le t.2.1 with he|ht0
            · exact Or.inl (Subtype.ext he.symm)
            rcases eq_or_lt_of_le t.2.2 with he|ht1
            · exact Or.inr (Subtype.ext he)
            exact (ht ⟨ht0,ht1⟩).elim
          rcases he with rfl|rfl
          · exact Or.inl (hBi hB0)
          · exact Or.inr (hBj hB1)
      have hCon:IsPreconnected (range β):=isPreconnected_range β.continuous
      have hLeft:=hCon.subset_left_of_subset_union hU hV hDis hRan ⟨β 0,mem_range_self _,hBi hB0⟩
      exact disjoint_left.1 hDis (hLeft (mem_range_self (1:I))) (hBj hB1)
    exact ⟨st,hst,i,j,β,hi,hj,hB0,hB1,hy ▸ hB⟩

end GeneralMultibrot.CanonicalActualSeparatorGapVisit
