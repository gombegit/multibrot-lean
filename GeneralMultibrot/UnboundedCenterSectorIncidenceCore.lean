/- Actual complementary-sector incidence for filled Julia centers.
Consecutive external rays at a boundary point cannot enclose two
different connected pieces of the punctured filled set. This follows
from genuine local connectivity and the already proved separating-ray
access theorem, not from a prescribed one-arm-per-sector diagram. -/
module
public import GeneralMultibrot.CenterRegulatedCont
public import GeneralMultibrot.ActualCutPointTwoRays
public import GeneralMultibrot.ActualCharacteristicSector

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterRegulatedCont
open GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCutPointTwoRays GeneralMultibrot.ActualCutPointRayAccessibility
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.UnboundedCenterSectorIncidenceCore
set_option maxHeartbeats 2500000

/-- The actual connected component of a punctured locally connected
compactum is relatively open and relatively closed, with the indicated
closed ambient pieces when the puncture is reinserted. -/
theorem component_cut_pieces {K:Set ℂ} (hK:IsClosed K) (hLC:LocallyConnectedSpace K)
    {v a:ℂ} (hv:v∈K) (ha:a∈K\{v}) :
    let D:=connectedComponentIn (K\{v}) a
    (D⊆K) ∧ v∉D ∧ IsClosed (D∪{v}) ∧ IsClosed (K\D):=by
  dsimp only
  let V:=K\{v}
  let D:=connectedComponentIn V a
  have hDV:D⊆V:=connectedComponentIn_subset _ _
  have hDK:D⊆K:=hDV.trans sdiff_subset
  have hvD:v∉D:=fun h=>(hDV h).2 rfl
  have h1:IsClosed (D∪{v}):=by
    let a':V:=⟨a,ha⟩
    obtain ⟨C,hC,hCe⟩:=isClosed_induced_iff.mp (isClosed_connectedComponent (x:=a'))
    have hDC:D=V∩C:=by
      rw [show D=Subtype.val '' connectedComponent a' from connectedComponentIn_eq_image ha,←hCe,Subtype.image_preimage_coe]
    have hE:D∪{v}=(K∩C)∪{v}:=by
      ext x;rw [hDC];constructor
      · rintro (hx|hx)
        · exact Or.inl ⟨hx.1.1,hx.2⟩
        · exact Or.inr hx
      · rintro (hx|hx)
        · by_cases he:x=v
          · exact Or.inr he
          · exact Or.inl ⟨⟨hx.1,he⟩,hx.2⟩
        · exact Or.inr hx
    rw [hE];exact (hK.inter hC).union isClosed_singleton
  have h2:IsClosed (K\D):=by
    apply isClosed_of_closure_subset
    intro x hx
    have hxK:x∈K:=closure_minimal sdiff_subset hK hx
    refine ⟨hxK,?_⟩
    intro hxD
    have hxne:x≠v:=(hDV hxD).2
    obtain ⟨N,hNsub,hNc,hxN,hNnd⟩:=LC.of_space hLC x hxK ({v}:Set ℂ)ᶜ
      (isClosed_singleton.isOpen_compl.mem_nhds hxne)
    have hNV:N⊆V:=fun y hy=>⟨(hNsub hy).2,(hNsub hy).1⟩
    have hND:N⊆D:=by
      have h:=hNc.subset_connectedComponentIn hxN hNV
      rwa [←connectedComponentIn_eq hxD] at h
    obtain ⟨O,hO,hON⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNnd
    obtain ⟨W,hWO,hWo,hxW⟩:=_root_.mem_nhds_iff.mp hO
    obtain ⟨y,hyW,hy⟩:=_root_.mem_closure_iff.mp hx W hWo hxW
    exact hy.2 (hND (hON ⟨hWO hyW,hy.1⟩))
  exact ⟨hDK,hvD,h1,h2⟩

/-- A landed ray at a point inside the actual open sector has an angle
representative in that very angular interval. -/
theorem angle_inside_actual_sector {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A B:ℝ} {q:ℂ} (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 q))
    {y:ℂ} (hy:y∈connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    {θ:ℝ} (hθ:θ∈landingAngles d hd c y):
    ∃ ϑ∈Ioo A B,ϑ∈landingAngles d hd c y:=by
  let G:=actualClosedRay hd c A q∪actualClosedRay hd c B q
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  obtain ⟨hUo,hWo,hDis,_,hEU,hEW⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  have hland:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 y):=by
    simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using hθ
  obtain ⟨t,htU,ht⟩:=((hland.eventually (hUo.mem_nhds hy)).and self_mem_nhdsWithin).exists
  have ht0:0<t:=ht
  let z:=physicalStrip hd c (t,θ)
  have hzPos:0<greenPotential d c z:=by rw [show z=physicalStrip hd c (t,θ) from rfl,physicalStrip_green hd hc ht0];exact ht0
  have hzCut:z∉G:=connectedComponentIn_subset _ _ htU
  rcases exterior_point_on_one_side hd hc hAB hB1 hA hB hzPos hzCut with he|he
  · obtain ⟨⟨s,ϑ⟩,⟨hs,hϑ⟩,hz⟩:=he
    obtain ⟨_,j,hj⟩:=
      (physicalStrip_fibers hd hc ht0 hs).mp (show physicalStrip hd c (t,θ)=physicalStrip hd c (s,ϑ) from hz.symm)
    change ϑ=θ+(j:ℝ) at hj
    exact ⟨ϑ,hϑ,by rw [hj];exact landingAngles_add_int hθ j⟩
  · exact (Set.disjoint_left.mp hDis htU (hEW he)).elim

/-- If two selected points lie in the same actual consecutive-ray gap,
they lie in the same connected component of K minus the vertex. -/
theorem consecutive_sector_single_component {d p:ℕ} (hd:2≤d) {c:ℂ}
    (hc:IsCenter d c p) {A B:ℝ} {q:ℂ}
    (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 q))
    (hq:q∈filledJuliaSet d c)
    (hNo:∀ θ∈Ioo A B,θ∉landingAngles d hd c q)
    {a b:ℂ} (ha:a∈filledJuliaSet d c\{q}) (hb:b∈filledJuliaSet d c\{q})
    (haU:a∈connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hbU:b∈connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))):
    b∈connectedComponentIn (filledJuliaSet d c\{q}) a:=by
  let K:=filledJuliaSet d c
  let G:=actualClosedRay hd c A q∪actualClosedRay hd c B q
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let D:=connectedComponentIn (K\{q}) a
  let E:=connectedComponentIn (K\{q}) b
  by_contra hbD
  obtain ⟨φ,hφ⟩:=actual_center_regulated_cont hd hc
  obtain ⟨hDK,hqD,hDc,hKD⟩:=component_cut_pieces hφ.compact.isClosed hφ.lc hq ha
  obtain ⟨hEK,hqE,hEc,hKE⟩:=component_cut_pieces hφ.compact.isClosed hφ.lc hq hb
  have hDE:Disjoint D E:=by
    refine Set.disjoint_left.mpr ?_
    intro x hxD hxE
    have he:D=connectedComponentIn (K\{q}) x:=connectedComponentIn_eq hxD
    have he':E=connectedComponentIn (K\{q}) x:=connectedComponentIn_eq hxE
    have hDE:D=E:=he.trans he'.symm
    apply hbD
    change b∈D
    rw [hDE];exact mem_connectedComponentIn hb
  have hline:=actual_closed_pair_line hd hc.mem_multibrotSet hA hB
  have hVG:K\{q}⊆Gᶜ:=by
    intro z hz hG
    have ho:z∈({q}:Set ℂ):=hline.2 ▸ (⟨hz.1,hG⟩:z∈K∩G)
    exact hz.2 ho
  have hDU:D⊆U:=by
    have hsub:D⊆Gᶜ:=(connectedComponentIn_subset _ _).trans hVG
    have h:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ha) hsub
    rwa [←connectedComponentIn_eq haU] at h
  have hEU:E⊆U:=by
    have hsub:E⊆Gᶜ:=(connectedComponentIn_subset _ _).trans hVG
    have h:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hb) hsub
    rwa [←connectedComponentIn_eq hbU] at h
  obtain ⟨y,hy,α,hα⟩:=any_piece_contains_landed_ray hd hc.mem_multibrotSet hDK hqD hDc hKD ⟨a,mem_connectedComponentIn ha⟩
  obtain ⟨y',hy',β,hβ⟩:=any_piece_contains_landed_ray hd hc.mem_multibrotSet hEK hqE hEc hKE ⟨b,mem_connectedComponentIn hb⟩
  obtain ⟨α',hα'I,hα'L⟩:=angle_inside_actual_sector hd hc.mem_multibrotSet hAB hB1 hA hB (hDU hy) hα
  obtain ⟨β',hβ'I,hβ'L⟩:=angle_inside_actual_sector hd hc.mem_multibrotSet hAB hB1 hA hB (hEU hy') hβ
  have hyNe:y≠y':=fun he=>Set.disjoint_left.mp hDE (he ▸ hy) hy'
  have hne:α'≠β':=fun he=>hyNe (tendsto_nhds_unique hα'L (he.symm ▸ hβ'L))
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨θ,hθ,hθL⟩:=actual_ray_between_separate_pieces hd hc.mem_multibrotSet hq hDK hqD hDc hKD
      h hα'L hβ'L hy (fun ha=>Set.disjoint_left.mp hDE ha hy') (fun he=>hqE (he ▸ hy'))
    exact hNo θ ⟨hα'I.1.trans hθ.1,hθ.2.trans hβ'I.2⟩ hθL
  · obtain ⟨θ,hθ,hθL⟩:=actual_ray_between_separate_pieces hd hc.mem_multibrotSet hq hEK hqE hEc hKE
      h hβ'L hα'L hy' (fun ha=>Set.disjoint_left.mp hDE hy ha) (fun he=>hqD (he ▸ hy))
    exact hNo θ ⟨hβ'I.1.trans hθ.1,hθ.2.trans hα'I.2⟩ hθL

end GeneralMultibrot.UnboundedCenterSectorIncidenceCore
