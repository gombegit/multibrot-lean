/- A true compact proper homotopy on the finite marked center disks
preserves each oriented physical endpoint label. The endpoints move
inside the actual disjoint compact union and cannot change components.
This discharges the index equalities needed to compare true raw class
metrics for arbitrary selected representatives. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalRawData
public import GeneralMultibrot.ActualPrimitiveRawReversal
@[expose] public section
noncomputable section
open Set Function Topology Metric unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitivePhysicalRawData
open GeneralMultibrot.ActualPrimitiveRawReversal
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
namespace GeneralMultibrot.ActualPrimitiveCompactEndLabels
set_option maxHeartbeats 4200000
variable {ι:Type*}[Finite ι](E:ι→ℂ≃ₜℂ)(B:ι→ℝ)
variable (hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad E B))
include hB hD in
theorem disk_disj:Pairwise (Disjoint on disk E):=by
  intro i j he
  exact (hD he).mono (image_mono (closedBall_subset_closedBall (hB i).le)) (image_mono (closedBall_subset_closedBall (hB j).le))
include hB hD in
theorem actual_hom_endpoint_label (a b:C(I₀,ℂ))(h:Hom (⋃u,disk E u) a b)
    (e:I₀)(he:e=0∨e=1){i j:ι}(hi:a e∈disk E i)(hj:b e∈disk E j):i=j:=by
  classical
  obtain ⟨H,h0,h1,hProper⟩:=hom_iff.1 h
  let g:I₀→ℂ:=fun t=>H (t,e)
  have hgc:Continuous g:=H.continuous.comp (continuous_id.prodMk continuous_const)
  let A:=disk E i
  let C:=⋃u:ι,⋃_:u≠i,disk E u
  have hA:IsClosed A:=((isCompact_closedBall (0:ℂ) 1).image (E i).continuous).isClosed
  have hC:IsClosed C:=isClosed_iUnion_of_finite fun u=>isClosed_iUnion_of_finite fun _ : u≠i=>
    ((isCompact_closedBall (0:ℂ) 1).image (E u).continuous).isClosed
  have hAC:Disjoint A C:=by
    apply disjoint_left.2
    intro x hx hy
    obtain ⟨u,hu⟩:=mem_iUnion.1 hy
    obtain ⟨hu',hxu⟩:=mem_iUnion.1 hu
    exact disjoint_left.1 (disk_disj E B hB hD hu') hxu hx
  have hS:range g⊆A∪C:=by
    rintro x ⟨t,rfl⟩
    have hMem:g t∈⋃u,disk E u:=by
      rcases he with he|he
      · subst e;exact (hProper t).1
      · subst e;exact (hProper t).2.1
    obtain ⟨u,hu⟩:=mem_iUnion.1 hMem
    by_cases hu':u=i
    · subst u;exact Or.inl hu
    · exact Or.inr (mem_iUnion.2 ⟨u,mem_iUnion.2 ⟨hu',hu⟩⟩)
  have hN:(range g∩A).Nonempty:=⟨g 0,⟨0,rfl⟩,by change H (0,e)∈disk E i;rw [h0];exact hi⟩
  have hRange:=stay hA hC hAC (isPreconnected_range hgc) hS hN
  have hJ:b e∈A:=by
    have hMem:=hRange (mem_range_self (1:I₀))
    change H (1,e)∈A at hMem; rwa [h1] at hMem
  by_contra he'
  exact disjoint_left.1 (disk_disj E B hB hD he') hJ hj

section
variable {K X:Set ℂ}(O:ℂ≃ₜℂ)(R:ℝ)(hR0:0<R)(hR1:R<1)(hCore:K⊆O ''ball (0:ℂ) R)
variable (T:↥(Y O (K:=K))≃ₜX)(M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))
variable (A:ι→ℂ≃ₜℂ)(r:ι→ℝ)
variable (hS:∀i,A i ''sphere 0 (r i)⊆X)
variable (hSh:∀i,∀z:X,‖(A i).symm (z:ℂ)‖<r i→(markRaw O E M hX z:ℂ)∈broad E B i)
variable {i j i' j':ι}
variable (p:RawData O R T E B M hX i j (A i) (A j) (r i) (r j))
variable (q:RawData O R T E B M hX i' j' (A i') (A j') (r i') (r j'))
variable (a b:C(I₀,ℂ))(ha:Proper (⋃u,disk E u) a)(hb:Proper (⋃u,disk E u) b)
variable (ha0:a 0∈disk E i)(ha1:a 1∈disk E j)(hb0:b 0∈disk E i')(hb1:b 1∈disk E j')
variable (hPA:PHom (markPath O E M p.chosen.path) (actualGap E a ha))
variable (hQB:PHom (markPath O E M q.chosen.path) (actualGap E b hb))
include hR0 hR1 hCore hB hD hS hSh ha0 ha1 hb0 hb1 hPA hQB in
/-- The class test can use ANY marked compact path in the same
unoriented class, including one with distinct listed orientation.
Its exact true raw proper class (or the reversed true raw class) is
proved; no matching index assumption is taken as an input. -/
theorem actual_HomU_raw_test(h:HomU (⋃u,disk E u) a b):
    PHom p.path q.path∨PHom p.path (q.path∘revJ):=by
  rcases h with h|h
  · have hi:=actual_hom_endpoint_label E B hB hD a b h 0 (Or.inl rfl) ha0 hb0
    have hj:=actual_hom_endpoint_label E B hB hD a b h 1 (Or.inr rfl) ha1 hb1
    subst i';subst j'
    exact Or.inl ((actual_raw_compact_class_iff O R hR0 hR1 hCore T E B M hX hB hD i j (A i) (A j) (r i) (r j)
      (hS i) (hS j) (hSh i) (hSh j) p q a b ha hb ha0 ha1 hPA hQB).2 h)
  · have hbr:=actual_reverse_gap E b hb
    have hb0':revp b 0∈disk E j':=by simpa [revp] using hb1
    have hb1':revp b 1∈disk E i':=by simpa [revp] using hb0
    have hi:=actual_hom_endpoint_label E B hB hD a (revp b) h 0 (Or.inl rfl) ha0 hb0'
    have hj:=actual_hom_endpoint_label E B hB hD a (revp b) h 1 (Or.inr rfl) ha1 hb1'
    subst j';subst i'
    let q':=reverseRawData O R T E B M hX j i (A j) (A i) (r j) (r i) q
    have hQ':PHom (markPath O E M q'.chosen.path) (actualGap E (revp b) hbr):=by
      rw [actual_gap_rev];exact phom_rev hQB
    exact Or.inr ((actual_raw_compact_class_iff O R hR0 hR1 hCore T E B M hX hB hD i j (A i) (A j) (r i) (r j)
      (hS i) (hS j) (hSh i) (hSh j) p q' a (revp b) ha hbr ha0 ha1 hPA hQ').2 h)
end
end GeneralMultibrot.ActualPrimitiveCompactEndLabels
#print axioms GeneralMultibrot.ActualPrimitiveCompactEndLabels.actual_HomU_raw_test
