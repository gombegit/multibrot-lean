/- Actual full compact holes in a bounded simply connected physical
plane region: exact homology generator bound via genuine simultaneous
supported collapse, then finite puncture rank. No local connectivity
of the compact holes. -/
module
public import GeneralMultibrot.ActualPrimitiveRelativeFamilyBuild
public import GeneralMultibrot.ActualPrimitiveRelativeCollapseInverse
public import GeneralMultibrot.CanonicalPhysicalEnds
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph
public import GeneralMultibrot.RouteOrderG
public import GeneralMultibrot.RoutePunctB
public import GeneralMultibrot.RouteSfA
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
@[expose] public section
noncomputable section
open Set Topology Function Complex Filter
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct GeneralMultibrot.RouteSf
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveRelativeFamilyBuild GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePhysicalExteriorRank
set_option autoImplicit false
set_option maxHeartbeats 3600000

/-- A homeomorphism of a physical domain with the plane restricts to
the actual punctured domains, with the true number of punctures. -/
theorem actual_punctured_rank {V P : Set ℂ} (β : ℂ≃ₜ V) {q : ℕ}
    (hP : (P∩V).encard≤q) : Gen q ↥(V\P) := by
  let Q : Set ℂ := {z | ((β z):ℂ)∈P}
  have hQ : Q.encard≤q := by
    let f : ℂ→ℂ := fun z=>β z
    have hf : Injective f := Subtype.val_injective.comp β.injective
    rw [←hf.encard_image]
    exact (encard_le_encard (t:=P∩V) (by rintro _ ⟨z,hz,rfl⟩;exact ⟨hz,(β z).2⟩)).trans hP
  let S : Set V := {z | (z:ℂ)∉P}
  have he : β '' Qᶜ=S := by
    ext z
    obtain ⟨w,rfl⟩ := β.surjective z
    rw [β.injective.mem_set_image]
    rfl
  let e : ↥Qᶜ≃ₜ (V\P : Set ℂ) :=
    (β.image Qᶜ).trans ((Homeomorph.setCongr he).trans
      { toFun := fun z=>⟨z.val.val,z.val.2,z.2⟩
        invFun := fun z=>⟨⟨z.val,z.2.1⟩,z.2.2⟩
        left_inv := fun _=>rfl
        right_inv := fun _=>rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop })
  exact gen_homeo e (gen_plane hQ)


theorem actual_exterior_homology_rank {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (L:PhysicalHoles U K)(hUb:Bornology.IsBounded U)(hUs:IsSimplyConnected U)
    (hconn:∀i,IsPreconnected (K i))(hfull:∀i,IsPreconnected (K i)ᶜ)
    (hn:∀i,(K i).Nontrivial):
    HGen p ↥(physicalDomain U K):=by
  let x:Fin p→ℂ:=fun i=>(hn i).nonempty.choose
  obtain ⟨V,F,hV,hF⟩:=actual_relative_collapse_family K (fun _=>U) x L.compact hconn hfull hn
    L.disj (fun _=>L.openU) L.sub (fun i=>(hn i).nonempty.choose_spec)
  have hHost:F.host⊆U:=iUnion_subset (fun i=>subset_closure.trans (hV i))
  have hMem(z:ℂ):F.map z∈U↔z∈U:=by
    by_cases hz:z∈F.host
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact ⟨fun _=>hHost hz,fun _=>hHost (mem_iUnion.2 ⟨i,(F.map_mem i z).2 hi⟩)⟩
    · rw[F.map_off z hz]
  have hMap(z:physicalDomain U K):F.map z.val∈U\range F.mark:=
    ⟨(hMem _).2 z.2.1,(F.E ⟨z.val,z.2.2⟩).2⟩
  have hInv(z:↥(U\range F.mark)):F.sigma z.val∈physicalDomain U K:=by
    exact ⟨(hMem _).1 (by rw[F.map_sigma z.2.2];exact z.2.1),F.sigma_maps z.2.2⟩
  let E:↥(physicalDomain U K)≃ₜ↥(U\range F.mark):=
    {toFun:=fun z=>⟨F.map z.val,hMap z⟩
     invFun:=fun z=>⟨F.sigma z.val,hInv z⟩
     left_inv:=fun z=>Subtype.ext (F.sigma_map z.2.2)
     right_inv:=fun z=>Subtype.ext (F.map_sigma z.2.2)
     continuous_toFun:=(F.map_continuous.comp continuous_subtype_val).subtype_mk hMap
     continuous_invFun:=(F.sigma_cont.comp_continuous continuous_subtype_val (fun z=>z.2.2)).subtype_mk hInv}
  have hProper:U≠univ:=fun he=>NormedSpace.unbounded_univ ℝ ℂ (he▸hUb)
  obtain ⟨Q,hQ,hQd,-⟩:=TauCeti.riemannMapping L.openU hUs hProper
  let β:ℂ≃ₜ↥U:=Homeomorph.unitBall.trans (hQd.toHomeomorphOfBijOn L.openU hQ).symm
  have hI:Injective F.mark:=by
    intro i j he
    by_contra hn
    have hi:F.mark i∈K i:=(F.D i).root
    have hj:F.mark j∈K j:=(F.D j).root
    exact disjoint_left.1 (L.disj i j hn) hi (he.symm▸hj)
  have hCard:(range F.mark∩U).encard≤(p:ℕ∞):=by
    refine (encard_le_encard inter_subset_left).trans ?_
    rw[hI.encard_range]
    simp
  exact (actual_punctured_rank β hCard).hgen.homeo E.symm
end GeneralMultibrot.ActualPrimitivePhysicalExteriorRank
