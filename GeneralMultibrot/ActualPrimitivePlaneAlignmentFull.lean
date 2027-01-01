/- Additive actual center SegmentAlign construction directly from the
literal plane Conc/Hom realizations of the checked PhysicalFillStep
and WholePhysicalFillStep. It does not reverse-engineer a physical
parametrized cut witness solely to recover its Conc. The Kahn model
is literally centerSys with actual_source_kahn. All retained-only
fields are extended outside R by a retained member, preserving every
geometry field; R=∅ is handled by zero mass in the amplification.
SOURCE-ONLY until the original CenterPrimitiveKahnSource cone returns. -/
module
public import GeneralMultibrot.CenterPrimitiveKahnSource
public import GeneralMultibrot.PrimitiveRetainedAlignment
public import GeneralMultibrot.ActualPrimitiveWholePhysicalFillStep
public import GeneralMultibrot.ActualPrimitiveCenterSphereClasses
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelExterior
open GeneralMultibrot.CenterPrimitiveKahnSource GeneralMultibrot.CenterPrimitiveKahnSphereBase
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitiveRetainedAlignment
open GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveSphereHorizontal (Sph inc holes diskImage coe_mem_diskImage)
open GeneralMultibrot.ActualPrimitiveCenterSphereClasses
namespace GeneralMultibrot.ActualPrimitivePlaneAlignmentFull
set_option maxHeartbeats 4000000
variable {d p:ℕ}[NeZero p]{c:ℂ}(hd:2≤d)(hc:IsCenter d c p)(M:MarkedCoordinates d p c)
variable (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))(hp:2≤p)
variable {κ w Wout Cerr:ℝ}(B:Arcs p κ w Wout Cerr){Λ:Type}(N:ℕ)(R:Set Λ)
structure RetainedPlaneGeometry where
  mark:B.Arc→C(unitInterval,ℂ)
  mark_proper:∀α,Proper (preDiskUnion d p c 0) (mark α)
  mark_nontriv:∀α,¬Trivial (preDiskUnion d p c 0) (mark α)
  mark_inj:∀α,Injective (mark α)
  mark_src:∀α,mark α 0∈closure (U d c (B.asrc α).val)
  rev_ne:∀α,B.rev α≠α
  mark_rev:∀α,mark (B.rev α)=revp (mark α)
  mark_disj:∀α α',α'≠α→α'≠B.rev α→Disjoint (range (mark α)) (range (mark α'))
  arc:Λ→B.Arc
  len:ℕ→Λ→ℕ
  seg:ℕ→Λ→ℕ→C(unitInterval,ℂ)
  seg_proper:∀t≤N,∀l∈R,∀n<len t l,Proper (preDiskUnion d p c t) (seg t l n)
  seg_nontriv:∀t≤N,∀l∈R,∀n<len t l,¬Trivial (preDiskUnion d p c t) (seg t l n)
  seg_inj:∀t≤N,∀l∈R,∀n<len t l,Injective (seg t l n)
  cut:∀t<N,∀l∈R,∀n<len t l,∃L b,
    (∀x∈L,∃i<len (t+1) l,x=seg (t+1) l i)∧
    Conc (preDiskUnion d p c (t+1)\preDiskUnion d p c t) L b∧Hom (preDiskUnion d p c t) b (seg t l n)
  whole:∀t≤N,∀l∈R,∃b,Conc (preDiskUnion d p c t\preDiskUnion d p c 0) (List.range (len t l) |>.map (seg t l)) b∧
    Hom (preDiskUnion d p c 0) b (mark (arc l))
variable (A:RetainedPlaneGeometry (d:=d) (c:=c) B N R)(hR:R.Nonempty)
def pick(l:Λ):Λ:=by
  classical
  exact if l∈R then l else hR.some
theorem pick_mem(l:Λ):pick R hR l∈R:=by
  classical
  unfold pick
  split_ifs with h
  · exact h
  · exact hR.some_mem
theorem pick_of_mem{l:Λ}(hl:l∈R):pick R hR l=l:=by
  classical
  unfold pick
  rw [if_pos hl]
variable (t:ℕ)(a:C(unitInterval,ℂ))
theorem actual_planar_HArc(hP:Proper (preDiskUnion d p c t) a)(hN:¬Trivial (preDiskUnion d p c t) a)(hI:Injective a):
    (centerSys hd hc M hDis hp).HArc t (inc.comp a):=by
  apply (actual_HArc hd hc M hDis hp t _).2
  have hQ:GeneralMultibrot.PrimitiveSphereHorizontal.Proper (preDiskUnion d p c t) (inc.comp a):=
    (GeneralMultibrot.PrimitiveSphereHorizontal.proper_coe_iff a).2 hP
  have hC:=level_disks_compact hd hc M t
  refine ⟨hQ,coe_mem_diskImage.2 hP.1,coe_mem_diskImage.2 hP.2.1,?_,inc.comp a,?_,OnePoint.coe_injective.comp hI⟩
  · intro hT
    exact hN ((GeneralMultibrot.PrimitiveSphereHorizontal.sphere_horizontal_trivial_iff hC a).1 hT)
  · exact sphere_hom_iff.1 (Hom.refl ((sphere_proper_iff (a:=inc.comp a)).2 hQ))

theorem actual_plane_conc_to_sphere(m n:ℕ){L:List C(unitInterval,ℂ)}{a:C(unitInterval,ℂ)}
    (h:Conc (preDiskUnion d p c n\preDiskUnion d p c m) L a):
    Conc ((centerSys hd hc M hDis hp).Dl n\(centerSys hd hc M hDis hp).Dl m) (L.map inc.comp) (inc.comp a):=by
  rw [actual_Dl hd hc M hDis hp,actual_Dl hd hc M hDis hp]
  exact Conc.map inc (J':=diskImage (preDiskUnion d p c n)\diskImage (preDiskUnion d p c m)) (fun z (hz : z∈preDiskUnion d p c n\preDiskUnion d p c m)=>⟨coe_mem_diskImage.2 hz.1,fun he=>hz.2 (coe_mem_diskImage.1 he)⟩) h

/-- The inputs of the constructor are exactly the true plane Conc
outputs and nontrivial compact representatives of the physical
fill-step/crossing family. No Kahn/alignment property is assumed. -/
def actual_plane_segment_alignment:SegmentAlign B Λ N where
  M:=centerSys hd hc M hDis hp
  K:=actual_source_kahn hd hc M hDis hp
  rev_ne:=A.rev_ne
  mark α:=inc.comp (A.mark α)
  mark_arc α:=actual_planar_HArc hd hc M hDis hp 0 (A.mark α) (A.mark_proper α) (A.mark_nontriv α) (A.mark_inj α)
  mark_src α:=coe_mem_diskImage.2 (A.mark_src α)
  mark_rev α:=by
    rw [A.mark_rev]
    change Hom ((centerSys hd hc M hDis hp).Fl 0) (inc.comp (revp (A.mark α))) (inc.comp (revp (A.mark α)))
    exact actual_plane_to_sphere_class hd hc M hDis hp 0 _ _ (Hom.refl ((A.mark_proper α).revp))
  mark_disj:=by
    refine ⟨fun α=>inc.comp (A.mark α),fun α=>⟨actual_plane_to_sphere_class hd hc M hDis hp 0 _ _ (Hom.refl (A.mark_proper α)),OnePoint.coe_injective.comp (A.mark_inj α)⟩,?_,?_⟩
    · intro α
      change range (inc.comp (A.mark (B.rev α))) = range (inc.comp (A.mark α))
      rw [A.mark_rev]
      change range (revp (inc.comp (A.mark α)))=range (inc.comp (A.mark α));exact range_revp _
    · intro α α' hne hn
      apply disjoint_left.2
      rintro _ ⟨s,rfl⟩ ⟨u,he⟩
      exact disjoint_left.1 (A.mark_disj α α' hne hn) (mem_range_self _) ⟨u,OnePoint.coe_injective he⟩
  arc l:=A.arc (pick R hR l)
  tlen t l:=A.len t (pick R hR l)
  tseg t l n:=inc.comp (A.seg t (pick R hR l) n)
  tseg_arc t ht l n hn:=actual_planar_HArc hd hc M hDis hp t _
    (A.seg_proper t ht _ (pick_mem R hR l) n hn) (A.seg_nontriv t ht _ (pick_mem R hR l) n hn) (A.seg_inj t ht _ (pick_mem R hR l) n hn)
  cut t ht l n hn:=by
    obtain ⟨L,b,hF,hC,hH⟩:=A.cut t ht _ (pick_mem R hR l) n hn
    refine ⟨L.map inc.comp,inc.comp b,?_,actual_plane_conc_to_sphere hd hc M hDis hp t (t+1) hC,actual_plane_to_sphere_class hd hc M hDis hp t _ _ hH⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩:=List.mem_map.1 ha
    obtain ⟨i,hi,he⟩:=hF x hx
    exact ⟨i,hi,congrArg inc.comp he⟩
  whole t ht l:=by
    obtain ⟨b,hC,hH⟩:=A.whole t ht _ (pick_mem R hR l)
    refine ⟨inc.comp b,?_,actual_plane_to_sphere_class hd hc M hDis hp 0 _ _ hH⟩
    simpa [List.map_map,Function.comp_def] using actual_plane_conc_to_sphere hd hc M hDis hp 0 t hC

theorem actual_alignment_len_eq(t:ℕ)(l:Λ)(hl:l∈R):
    (actual_plane_segment_alignment hd hc M hDis hp B N R A hR).tlen t l=A.len t l:=by
  change A.len t (pick R hR l)=A.len t l;rw [pick_of_mem R hR hl]
theorem actual_alignment_seg_eq(t:ℕ)(l:Λ)(hl:l∈R)(n:ℕ):
    (actual_plane_segment_alignment hd hc M hDis hp B N R A hR).tseg t l n=inc.comp (A.seg t l n):=by
  change inc.comp (A.seg t (pick R hR l) n)=inc.comp (A.seg t l n);rw [pick_of_mem R hR hl]
end GeneralMultibrot.ActualPrimitivePlaneAlignmentFull
#print axioms GeneralMultibrot.ActualPrimitivePlaneAlignmentFull.actual_plane_segment_alignment
