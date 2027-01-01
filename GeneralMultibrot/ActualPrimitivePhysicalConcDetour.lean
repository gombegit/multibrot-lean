/- Exact finite physical raw Conc detour. Only connectors inside
newly filled actual Jordan disks are replaced by true arcs on the
same physical boundary. The retained raw pieces remain pointwise
the same finite list. The homotopy is fixed-end in the true older
source exterior and the resulting entire middle is in the finer
source exterior. -/
module
public import GeneralMultibrot.ActualPrimitiveConcBoundaryDetour
public import GeneralMultibrot.ActualPrimitiveConcJoinClass
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveConcJoinClass
open GeneralMultibrot.ActualPrimitiveConcBoundaryDetour
namespace GeneralMultibrot.ActualPrimitivePhysicalConcDetour
set_option maxHeartbeats 3000000
local notation "I₀"=>unitInterval

theorem actual_conc_all_maps {X:Type*}[TopologicalSpace X]{V J:Set X}
    {L:List C(I₀,X)}{a:C(I₀,X)}(h:Conc J L a)(hJ:J⊆V)
    (hL:∀g∈L,∀s,g s∈V):∀t,a t∈V:=by
  induction h with
  |single g=>exact hL g (by simp)
  |cons g e b L h0 h1 he hb ih=>
    intro t
    rcases glue_cases h0 h1 t with ⟨u,hu,_⟩|⟨u,hu⟩|⟨u,hu,_⟩ <;> rw [hu]
    · exact hL g (by simp) u
    · exact hJ (he u)
    · exact ih (fun a ha=>hL a (by simp [ha])) u

variable {ι:Type*}[Finite ι](E:ι→ℂ≃ₜℂ)
def Closed:=(⋃i,filled (E i))
def Boundary:=(⋃i,contour (E i))
variable (hD:Pairwise (Disjoint on fun i=>filled (E i)))

theorem closed_disk_closed(i:ι):IsClosed (filled (E i)):=
  ((isCompact_closedBall (0:ℂ) 1).image (E i).continuous).isClosed
theorem boundary_sub:Boundary E⊆Closed E:=by
  intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,image_mono sphere_subset_closedBall hi⟩

include hD in
theorem actual_new_connector_detour(e:C(I₀,ℂ))(he:∀t,e t∈Closed E)
    (h0:e 0∈Boundary E)(h1:e 1∈Boundary E):
    ∃b:C(I₀,ℂ),(∀t,b t∈Boundary E)∧b 0=e 0∧b 1=e 1:=by
  obtain ⟨i,hi⟩:=mem_iUnion.mp h0
  have hiD:e 0∈filled (E i):=image_mono sphere_subset_closedBall hi
  have hStay:=actual_connected_join_in_disk (fun i=>filled (E i)) (closed_disk_closed E) hD e he i hiD
  obtain ⟨j,hj⟩:=mem_iUnion.mp h1
  have hij:j=i:=by
    by_contra hn
    exact disjoint_left.mp (hD hn) (image_mono sphere_subset_closedBall hj) (hStay 1)
  subst j
  obtain ⟨b,hb,hb0,hb1,_⟩:=actual_boundary_detour (E i) e
    (by rintro z ⟨t,rfl⟩;exact hStay t) hi hj
  exact ⟨b,fun t=>mem_iUnion.mpr ⟨i,hb (mem_range_self t)⟩,hb0,hb1⟩

include hD in
theorem actual_boundary_conc (L:List C(I₀,ℂ))(γ:C(I₀,ℂ))
    (hC:Conc (Closed E) L γ)
    (hEnds:∀g∈L,((g 0∈Closed E) → g 0∈Boundary E)∧((g 1∈Closed E) → g 1∈Boundary E)):
    ∃δ:C(I₀,ℂ),Conc (Boundary E) L δ∧δ 0=γ 0∧δ 1=γ 1:=by
  induction hC with
  |single g=>exact ⟨g,Conc.single _,rfl,rfl⟩
  |cons g e b L h0 h1 he hb ih=>
    have hEndg:=hEnds g (by simp)
    have hEndL:∀a∈L,((a 0∈Closed E) → a 0∈Boundary E)∧((a 1∈Closed E) → a 1∈Boundary E):=
      fun a ha=>hEnds a (by simp [ha])
    obtain ⟨δ,hδ,hδ0,hδ1⟩:=ih hEndL
    have he0:e 0∈Boundary E:=h0 ▸ (hEndg.2 (h0.symm ▸ he 0))
    obtain ⟨a,ha⟩:∃a,L.head?=some a:=by
      cases L with
      |nil=>exact False.elim (hb.ne_nil rfl)
      |cons a L=>exact ⟨a,rfl⟩
    have hb0:b 0=a 0:=concat_start hb a ha
    have haL:a∈L:=List.mem_of_head? ha
    have he1:e 1∈Boundary E:=by
      rw [h1,hb0]
      exact (hEndL a haL).1 (hb0 ▸ (h1 ▸ he 1))
    obtain ⟨e',he',he'0,he'1⟩:=actual_new_connector_detour E hD e he he0 he1
    have h'0:g 1=e' 0:=h0.trans he'0.symm
    have h'1:e' 1=δ 0:=he'1.trans (h1.trans hδ0.symm)
    refine ⟨glue g e' δ h'0 h'1,Conc.cons _ _ _ _ h'0 h'1 he' hδ,?_,?_⟩
    · rw [glue_zero,glue_zero]
    · rw [glue_one,glue_one,hδ1]

include hD in
theorem actual_physical_conc_detour {Xold Xfine:Set ℂ}
    (hO:Closed E⊆Xold)(hN:Boundary E⊆Xfine)
    (L:List C(I₀,ℂ))(γ:C(I₀,ℂ))(hC:Conc (Closed E) L γ)
    (hEnds:∀g∈L,((g 0∈Closed E) → g 0∈Boundary E)∧((g 1∈Closed E) → g 1∈Boundary E))
    (hRaw:∀g∈L,∀t,g t∈Xold∩Xfine):
    ∃δ:C(I₀,ℂ),Conc (Boundary E) L δ∧(∀t,δ t∈Xfine)∧δ 0=γ 0∧δ 1=γ 1∧
      ∃H:C(I₀×I₀,ℂ),(∀t,H (0,t)=γ t)∧(∀t,H (1,t)=δ t)∧
        (∀s,H (s,0)=γ 0)∧(∀s,H (s,1)=γ 1)∧∀z,H z∈Xold:=by
  obtain ⟨δ,hδ,hδ0,hδ1⟩:=actual_boundary_conc E hD L γ hC hEnds
  have hδC:Conc (Closed E) L δ:=conc_enlarge (boundary_sub E) hδ
  have hJ:JoinFact (Closed E):=actual_closed_disk_join_homotopy
    (fun i=>filled (E i)) (closed_disk_closed E) hD (fun i=>(E i).image (closedBall (0:ℂ) 1))
  obtain ⟨H,hH0,hH1,hHC⟩:=actual_same_list_family hJ hC hδC
  refine ⟨δ,hδ,actual_conc_all_maps hδ hN (fun g hg t=>(hRaw g hg t).2),hδ0,hδ1,
    H,?_,?_,?_,?_,?_⟩
  · intro t;exact congrArg (fun a:C(I₀,ℂ)=>a t) hH0
  · intro t;exact congrArg (fun a:C(I₀,ℂ)=>a t) hH1
  · intro s;exact (concat_ends_equal (hHC s) hC).1
  · intro s;exact (concat_ends_equal (hHC s) hC).2
  · intro z
    exact actual_conc_all_maps (hHC z.1) hO (fun g hg t=>(hRaw g hg t).1) z.2
end GeneralMultibrot.ActualPrimitivePhysicalConcDetour
#print axioms GeneralMultibrot.ActualPrimitivePhysicalConcDetour.actual_physical_conc_detour
