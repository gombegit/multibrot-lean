/-
Private general-degree Multibrot.
The marked route-ordering source's only rectangle assumption is
discharged by the actual checked collared topological theorem.
References Kurik MLC/SurfaceCoverC–G, pin
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
-/
module
public import GeneralMultibrot.RouteOrderF
public import GeneralMultibrot.RouteOrderG

@[expose] public section

open Set Topology Function
noncomputable section
namespace GeneralMultibrot.RouteOrder

/-- Same actual two-sided periodic collar, translated between the
source route-ordering data and our checked rectangle geometry. -/
def Ring.toChecked {X : Type} [TopologicalSpace X] (C : Ring X) :
    GeneralMultibrot.BoundaryCollarPush.Ring X :=
  ⟨C.E,C.cont,C.opn,C.per,C.inj⟩

/-- Exact source marked-rectangle fact, verified from actual universal
cover, finite-collar push and Schoenflies. -/
theorem rectFact_checked : RectFact := by
  intro X _ _ _ hX S hSf C C' sC sC' hCC a b ha hb hab hH u hu v hv u' hu' v' hv' a0 b0 a1 b1 huv
  obtain ⟨H,Hc,HS,Hb,Ht,Hl,Hr⟩ := hH.exists_map
  let Ca := C.toChecked
  let Cb := C'.toChecked
  have hSurf : GeneralMultibrot.BoundaryCollarPush.Surf S := by
    intro x hx
    rcases hSf x hx with h | ⟨R,hR,s,hs⟩
    · exact .inl h
    · exact .inr ⟨R.toChecked,hR,s,hs⟩
  have hA : GeneralMultibrot.BoundaryCollarPush.Arc S Ca Cb (fun t => H (0,t)) := by
    have e : (fun t => H (0,t)) = a := funext Hl
    rw [e]
    exact ⟨ha.cont,ha.inj,ha.sub,ha.int⟩
  have hB : GeneralMultibrot.BoundaryCollarPush.Arc S Ca Cb (fun t => H (1,t)) := by
    have e : (fun t => H (1,t)) = b := funext Hr
    rw [e]
    exact ⟨hb.cont,hb.inj,hb.sub,hb.int⟩
  have hDis : Disjoint (range fun t => H (0,t)) (range fun t => H (1,t)) := by
    rw [funext Hl,funext Hr]
    exact hab
  obtain ⟨Φ,hΦ⟩ := GeneralMultibrot.MarkedRouteRegion.actual_proper_homotopy_rectangle
    hX hSurf Ca Cb sC sC' hCC ⟨H,Hc⟩ HS Hb Ht hA hB hDis hu hv hu' hv'
    ((Hl 0).trans a0) ((Hr 0).trans b0) ((Hl 1).trans a1) ((Hr 1).trans b1)
  refine ⟨Φ,hΦ.cont,hΦ.inj,hΦ.sub,fun t => (hΦ.left t).trans (Hl t),
    fun t => (hΦ.right t).trans (Hr t),?_,hΦ.roof,hΦ.opn,hΦ.rel⟩
  change (fun s => Φ (s,0)) '' Ioo 0 1 = Ca.c '' Ioo u v
  simpa only [uIoo_of_lt huv] using hΦ.base

end GeneralMultibrot.RouteOrder
