/- Literal corrected fine ActualPrimitiveCycleIndex.phase is actual low collar fill. Source-only
pending restored prepared source and canonical contour generic chain. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedSource
public import GeneralMultibrot.ActualPrimitiveCanonicalContours
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveCanonicalContours
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
set_option maxHeartbeats 3600000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}
variable {hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)

/-- Every true low-height point below the prepared marked contour
belongs to its corresponding open ActualPrimitiveCycleIndex.phase mark. This follows from
connectedness, actual end-neighborhood convergence, and the precise
physical contour equation, not from label convention. -/
theorem actual_prepared_low_inside (i:ZMod p):
    P (some (ActualPrimitiveCycleIndex.phase i)) '' S (Q.r (some (ActualPrimitiveCycleIndex.phase i))) ⊆Q.M.B i:=by
  let e:Option (Fin p):=some (ActualPrimitiveCycleIndex.phase i)
  let r:=Q.r e
  have hr:0<r:=Q.hrPos _
  have hrk:r<Q.L.k e:=(Q.hr e).2.trans (half_lt_self (Q.L.pos e))
  have hrh:r<h e:=hrk.trans ((Q.L.half e).trans_lt (half_lt_self (H.pos e)))
  have hDis:Disjoint (P e '' S r) (frontier (Q.M.B i)):=by
    rw [Q.hFr i]
    apply disjoint_left.2
    rintro x ⟨z,hz,rfl⟩ ⟨t,ht,hEq⟩
    let v:ℂ:=(t:ℂ)+(r:ℂ)*I
    have hv:v∈S (Q.L.k e):=by change v.im∈Ioo 0 (Q.L.k e);simpa [v] using And.intro hr hrk
    have hze:z∈S (Q.L.k e):=S_mono hrk.le hz
    obtain ⟨n,hn⟩:=Q.L.fibers e z hze v hv hEq.symm
    have he:r=z.im:=by simpa [v] using congrArg Complex.im hn
    exact hz.2.ne he.symm
  have hB:Q.M.B i∈physicalF U K e:=by
    change Q.M.B i∈𝓝ˢ (K (ActualPrimitiveCycleIndex.phase i))
    exact (Q.M.Bopen i).mem_nhdsSet.mpr (by rw [←Q.fineCore i];exact Q.M.Ksub i)
  obtain ⟨δ,hδ,hLow⟩:=(H.af e).low (Q.M.B i) hB
  let z:ℂ:=(min δ r/2:ℝ)*I
  have hz:z∈S r:=by
    change z.im∈Ioo 0 r
    have hIm:z.im=min δ r/2:=by simp [z]
    rw [hIm]
    exact ⟨half_pos (lt_min hδ hr),(half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _)⟩
  have hzδ:z.im<δ:=by simpa [z] using (half_lt_self (lt_min hδ hr)).trans_le (min_le_left δ r)
  have hHit:(P e '' S r∩Q.M.B i).Nonempty:=
    ⟨P e z,mem_image_of_mem _ hz,hLow z (S_mono hrh.le hz) hzδ⟩
  exact ((GeneralMultibrot.CanonicalStripAutomorphism.convex_S r).isPreconnected.image _ ((H.af e).diff.continuousOn.mono (S_mono hrh.le))).subset_of_disjoint_frontier hDis hHit

theorem actual_prepared_height_line (i:ZMod p){z:ℂ}
    (hz:z.im=Q.r (some (ActualPrimitiveCycleIndex.phase i))):P (some (ActualPrimitiveCycleIndex.phase i)) z∈frontier (Q.M.B i):=by
  rw [Q.hFr i]
  let e:Option (Fin p):=some (ActualPrimitiveCycleIndex.phase i)
  have hHeight:0<Q.r e:=Q.hrPos _
  have hHalf:Q.r e<h e:=((Q.hr e).2.trans (half_lt_self (Q.L.pos e))).trans
    ((Q.L.half e).trans_lt (half_lt_self (H.pos e)))
  have hRep:z=(z.re:ℂ)+(Q.r e:ℂ)*I:=by rw [←hz];exact (Complex.re_add_im z).symm
  have hW:=(actual_low_circle_real_param H e hHeight hHalf).2 z.re
  change P e ((z.re:ℂ)+(Q.r e:ℂ)*I)∈_ at hW
  rwa [←hRep] at hW

/-- The prepared actual marks are exactly these low collar fills,
using the complementary equality of the literal trimmed domain. -/
theorem actual_prepared_fine_fill (i:ZMod p):
    Q.M.B i=K (ActualPrimitiveCycleIndex.phase i)∪P (some (ActualPrimitiveCycleIndex.phase i)) '' S (Q.r (some (ActualPrimitiveCycleIndex.phase i))) :=by
  refine subset_antisymm ?_ (union_subset (by rw [←Q.fineCore i];exact Q.M.Ksub i) (actual_prepared_low_inside Q i))
  intro x hx
  by_contra hn
  have hxU:x∈U:=Q.O.inside i hx
  have hxY:x∈physicalDomain U K:=by
    refine ⟨hxU,?_⟩
    intro hK
    obtain ⟨j,hj⟩:=mem_iUnion.1 hK
    let k:=ZMod.finEquiv p j
    have hk:ActualPrimitiveCycleIndex.phase k=j:=by simp [k,ActualPrimitiveCycleIndex.phase]
    have hxk:x∈Q.M.B k:=Q.M.Ksub k (by rw [Q.fineCore k,hk];exact hj)
    by_cases he:k=i
    · exact hn (Or.inl (by rwa [←he,hk]))
    · exact disjoint_left.1 (Q.fineDisj he) (subset_closure hxk) (subset_closure hx)
  have hxT:x∈trimmed H Q.L Q.r:=by
    refine ⟨hxY,?_⟩
    intro e z hz heq
    cases e with
    | none=>rw [Q.hrZero];exact hz.1
    | some j=>
      by_contra! hh
      let k:=ZMod.finEquiv p j
      have hk:ActualPrimitiveCycleIndex.phase k=j:=by simp [k,ActualPrimitiveCycleIndex.phase]
      have hxcl:x∈closure (Q.M.B k):=by
        rcases lt_or_eq_of_le hh with hlt|he
        · apply subset_closure
          apply actual_prepared_low_inside Q k
          rw [hk]
          exact ⟨z,⟨hz.1,hlt⟩,heq⟩
        · apply frontier_subset_closure
          rw [←heq]
          simpa only [hk] using (actual_prepared_height_line Q k (z:=z) (by rwa [hk]))
      have hki:k=i:=by
        by_contra hne
        exact disjoint_left.1 (Q.fineDisj hne) hxcl (subset_closure hx)
      have hji:j=ActualPrimitiveCycleIndex.phase i:=by rw [←hk,hki]
      rw [hji] at hh heq
      rcases lt_or_eq_of_le hh with hlt|he
      · exact hn (Or.inr ⟨z,⟨hz.1,hlt⟩,heq⟩)
      · have hF:x∈frontier (Q.M.B i):=heq ▸ actual_prepared_height_line Q i he
        exact hF.2 ((Q.M.Bopen i).interior_eq.symm ▸ hx)
  rw [Q.hV] at hxT
  exact hxT.2 (mem_iUnion.2 ⟨i,subset_closure hx⟩)
end GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
