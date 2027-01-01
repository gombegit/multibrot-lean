/-
Private general-degree Multibrot DL5. Attachment sectors can
overlap outside the compact obstacle. Only their labels ON
the obstacle must be disjoint; the actual closed-side crossing
argument is valid with precisely that weaker condition.
Entire real free side gives a genuine opposite-label excursion
in the complement of the actual compact obstacle.
-/
module
public import GeneralMultibrot.ActualDLPhysicalAttachmentLabels
public import GeneralMultibrot.ActualDLCrossing

@[expose] public section
open Set Filter Topology Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- Actual compact-time crossing with open labels that may
overlap OFF the closed physical obstacle. Disjointness on the
obstacle is exactly what the extremal-contact proof uses. -/
theorem actual_closed_side_excursion_on_obstacle {X A B Z:Set ℂ}{g:ℝ→ℂ}{s t:ℝ}
    (hst:s<t)(hA:IsOpen A)(hB:IsOpen B)
    (hAB:∀z∈Z,z∈A→z∈B→False)(hZ:Z⊆A∪B)
    (hZc:IsClosed ((↑) ⁻¹' Z:Set X))(hg:ContinuousOn g (Icc s t))
    (hm:MapsTo g (Icc s t) X)(h₁:g s∈Z∩A)(h₂:g t∈Z∩B):
    ∃s' t',s≤s'∧s'<t'∧t'≤t∧(∀r∈Ioo s' t',g r∉Z)∧g s'∈Z∩A∧g t'∈Z∩B:=by
  obtain ⟨F,hF,hFe⟩:=isClosed_induced_iff.mp hZc
  have hFZ:∀x∈X,(x∈F↔x∈Z):=fun x hx=>Set.ext_iff.mp hFe ⟨x,hx⟩
  have cA(u:ℝ)(hu:u≤t):IsCompact (Icc s u∩g ⁻¹'(F∩Bᶜ)):=
    isCompact_Icc.of_isClosed_subset ((hg.mono (Icc_subset_Icc_right hu)).preimage_isClosed_of_isClosed isClosed_Icc (hF.inter hB.isClosed_compl)) inter_subset_left
  have cB:IsCompact (Icc s t∩g ⁻¹'(F∩Aᶜ)):=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc (hF.inter hA.isClosed_compl)) inter_subset_left
  obtain ⟨t',⟨⟨t1,t2⟩,t3,t4⟩,t5⟩:=cB.exists_isLeast
    ⟨t,⟨hst.le,le_rfl⟩,(hFZ _ (hm ⟨hst.le,le_rfl⟩)).2 h₂.1,
      fun h=>hAB _ h₂.1 h h₂.2⟩
  obtain ⟨s',⟨⟨s1,s2⟩,s3,s4⟩,s5⟩:=(cA t' t2).exists_isGreatest
    ⟨s,⟨le_rfl,t1⟩,(hFZ _ (hm ⟨le_rfl,hst.le⟩)).2 h₁.1,
      fun h=>hAB _ h₁.1 h₁.2 h⟩
  have ht:g t'∈Z∩B:=have h:=(hFZ _ (hm ⟨t1,t2⟩)).1 t3;⟨h,(hZ h).resolve_left t4⟩
  have hs:g s'∈Z∩A:=have h:=(hFZ _ (hm ⟨s1,s2.trans t2⟩)).1 s3;⟨h,(hZ h).resolve_right s4⟩
  refine ⟨s',t',s1,lt_of_le_of_ne s2 (fun e=>s4 (e ▸ ht.2)),t2,fun r hr hZr=>?_,hs,ht⟩
  have hrm:r∈Icc s t:=⟨s1.trans hr.1.le,hr.2.le.trans t2⟩
  have hrF:=(hFZ _ (hm hrm)).2 hZr
  rcases hZ hZr with h|h
  · exact absurd (s5 ⟨⟨hrm.1,hr.2.le⟩,hrF,fun hb=>hAB _ hZr h hb⟩) hr.1.not_ge
  · exact absurd (t5 ⟨hrm,hrF,fun ha=>hAB _ hZr ha h⟩) hr.2.not_ge

/-- The open lifted sector regions whose actual real attachment
lies before a fixed free side. -/
def leftAttachmentRegions {T K Y:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h)(u:ℝ):Set ℂ:=
  ⋃ D:{D:LiftedAttachment T K Y θ P h R //D.mark≤u},D.1.region

/-- The open lifted sector regions whose actual real attachment
lies after a fixed free side. -/
def rightAttachmentRegions {T K Y:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h)(v:ℝ):Set ℂ:=
  ⋃ D:{D:LiftedAttachment T K Y θ P h R //v≤D.mark},D.1.region

/-- A genuine physical free collar excludes every ordinary
attachment phase of the actual added compact obstacle. This
converts a verified open ordinary collar, not merely a list of
excluded abstract marks, to a closure exclusion. -/
theorem actual_free_collar_excludes_attachment_closure {T K:Set ℂ}
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)(R:ReflectedOrdinaryEnd θ P h)
    {u v:ℝ}
    (hFree:∀x∈Ioo u v,∃δ>0,∀ w∈Metric.ball (R.axisPhase x) δ,1<‖w‖→φ w∉T\K):
    ∀x∈Ioo u v,R.axisPhase x∉closure (θ '' (T\K)):=by
  intro x hx hcl
  obtain ⟨δ,hδ,hD⟩:=hFree x hx
  obtain ⟨w,hw,⟨z,hz,rfl⟩⟩:=mem_closure_iff_nhds.mp hcl _ (Metric.ball_mem_nhds _ hδ)
  exact hD _ hw (E.theta_maps hz.2) (by rwa [E.right _ hz.2])

/-- Actual lifted real attachment partition across the full
free mark interval. The regions are genuinely open; they cover
all lifted added obstacle contacts and have no overlap THERE.
No global disjointness between physical sector neighborhoods is
asserted or required. -/
theorem actual_free_side_attachment_partition {T K Y:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hY:IsOpen Y)(hYK:Y⊆Kᶜ)
    (A:AF Y N P h)(R:ReflectedOrdinaryEnd θ P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (hRegions:∀z∈T\K,∃ B:PhysicalAttachment T K Y,z∈B.B)
    {u v:ℝ}(huv:u<v)
    (hFree:∀x∈Ioo u v,R.axisPhase x∉closure (θ '' (T\K))):
    let L:=leftAttachmentRegions (T:=T) (K:=K) (Y:=Y) R u
    let R₀:=rightAttachmentRegions (T:=T) (K:=K) (Y:=Y) R v
    let Z:=S h∩P⁻¹'(T\K)
    IsOpen L∧IsOpen R₀∧Z⊆L∪R₀∧∀z∈Z,z∈L→z∈R₀→False:=by
  dsimp only
  refine ⟨isOpen_iUnion (fun D=>D.1.region_open A),
    isOpen_iUnion (fun D=>D.1.region_open A),?_ ,?_⟩
  · intro z hz
    obtain ⟨B,hB⟩:=hRegions (P z) hz.2
    obtain ⟨D,_,_,hDz⟩:=actual_lifted_attachment_exists E hK hY hYK A R hFib B hz.1 ⟨hB,hz.2⟩
    by_cases hle:D.mark≤u
    · exact Or.inl (mem_iUnion.mpr ⟨⟨D,hle⟩,hDz⟩)
    · have hge:v≤D.mark:=by
        by_contra! hv
        exact hFree _ ⟨lt_of_not_ge hle,hv⟩ D.phase_in_obstacle_closure
      exact Or.inr (mem_iUnion.mpr ⟨⟨D,hge⟩,hDz⟩)
  · intro z hz hL hR
    obtain ⟨D,hDz⟩:=mem_iUnion.mp hL
    obtain ⟨D',hD'z⟩:=mem_iUnion.mp hR
    have he:=actual_lifted_attachment_on_obstacle_unique A D.1 D'.1 hDz hD'z hz.2
    linarith [D.2,D'.2]

/-- The real whole free-side separation now gives a literal
actual subexcursion of the old lifted path, from a genuine
left attached obstacle component to a genuine right one,
entirely outside the compact obstacle on the open interval.
Both terminal real attachment labels are recovered. -/
theorem actual_free_side_lifted_excursion {T K Y:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hTc:IsCompact T)(hY:IsOpen Y)(hYK:Y⊆Kᶜ)
    (A:AF Y N P h)(R:ReflectedOrdinaryEnd θ P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (hRegions:∀z∈T\K,∃ B:PhysicalAttachment T K Y,z∈B.B)
    {u v:ℝ}(huv:u<v)
    (hFree:∀x∈Ioo u v,R.axisPhase x∉closure (θ '' (T\K)))
    {g:ℝ→ℂ}{s t:ℝ}(hst:s<t)(hg:ContinuousOn g (Icc s t))
    (hm:MapsTo g (Icc s t) (S h))
    (h₁:P (g s)∈T\K)(h₂:P (g t)∈T\K)
    (D D':LiftedAttachment T K Y θ P h R)
    (hLs:g s∈D.region)(hRt:g t∈D'.region)(hMark:D.mark≤u)(hMark':v≤D'.mark):
    ∃s' t',s≤s'∧s'<t'∧t'≤t∧
      (∀r∈Ioo s' t',P (g r)∉T)∧P (g s')∈T\K∧P (g t')∈T\K∧
      ∃ B B':LiftedAttachment T K Y θ P h R,
        g s'∈B.region∧g t'∈B'.region∧B.mark≤u∧v≤B'.mark:=by
  let L:=leftAttachmentRegions (T:=T) (K:=K) (Y:=Y) R u
  let R₀:=rightAttachmentRegions (T:=T) (K:=K) (Y:=Y) R v
  let Z:=S h∩P⁻¹'(T\K)
  obtain ⟨hLo,hRo,hCov,hDis⟩:=actual_free_side_attachment_partition E hK hY hYK A R hFib hRegions huv hFree
  have hZc:IsClosed ((Subtype.val:S h→ℂ)⁻¹'Z):=by
    have hc:Continuous (fun z:S h=>P z):=continuousOn_iff_continuous_domRestrict.mp A.diff.continuousOn
    have he:(Subtype.val:S h→ℂ)⁻¹'Z=(fun z:S h=>P z)⁻¹'T:=by
      ext z
      exact ⟨fun hz=>hz.2.1,fun hz=>⟨z.2,hz,hYK (A.maps z.2)⟩⟩
    rw [he]
    exact hTc.isClosed.preimage hc
  obtain ⟨s',t',hs',hst',ht',hNo,hL,hR⟩:=actual_closed_side_excursion_on_obstacle
    (X:=S h) (A:=L) (B:=R₀) (Z:=Z) hst hLo hRo hDis hCov hZc hg hm
    ⟨⟨hm ⟨le_rfl,hst.le⟩,h₁⟩,mem_iUnion.mpr ⟨⟨D,hMark⟩,hLs⟩⟩
    ⟨⟨hm ⟨hst.le,le_rfl⟩,h₂⟩,mem_iUnion.mpr ⟨⟨D',hMark'⟩,hRt⟩⟩
  obtain ⟨B,hB⟩:=mem_iUnion.mp hL.2
  obtain ⟨B',hB'⟩:=mem_iUnion.mp hR.2
  refine ⟨s',t',hs',hst',ht',?_ ,hL.1.2,hR.1.2,B.1,B'.1,hB,hB',B.2,B'.2⟩
  intro r hr hrT
  have hrS:=hm ⟨hs'.trans hr.1.le,hr.2.le.trans ht'⟩
  exact hNo r hr ⟨hrS,hrT,hYK (A.maps hrS)⟩

end GeneralMultibrot.ActualDLRealAttachment
