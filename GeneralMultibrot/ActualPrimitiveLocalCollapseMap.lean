/- Exact proper surjective local compact collapse and fibers,
derived from the literal physical round-coordinate formula.
Recovered proof draft; fresh kernel check required. -/
module
public import GeneralMultibrot.ActualPrimitiveLocalCollapse
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.ActualPrimitiveLocalCollapse
open GeneralMultibrot.ActualPrimitiveFiniteCollapse
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveLocalCollapseMap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
variable {U K:Set ℂ}(C:Data U K)

theorem actual_inside_rad_lt {z:↥(closure U\K)}(hz:(z:ℂ)∈U):
    ((C.collar.symm z).1:ℝ)<1:=by
  have hT:((C.collar.symm z).1:ℝ)≤1:=(C.collar.symm z).1.2.2
  by_contra! h
  have he:((C.collar.symm z).1:ℝ)=1:=hT.antisymm h
  let u:↥(frontier U):=(C.collar.symm z).2
  have hE:C.collar.symm z=(⟨1,one_pos,le_rfl⟩,u):=Prod.ext (Subtype.ext he) rfl
  have hZ:(z:ℂ)=(u:ℂ):=by rw[←show (C.collar (C.collar.symm z):ℂ)=z by rw[C.collar.apply_symm_apply],hE,C.outer]
  exact u.2.2 (C.open_disk.interior_eq.symm▸(hZ▸hz))

theorem actual_map_in {z:ℂ}(hz:z∈U):C.map z∈U:=by
  by_cases h:z∈K
  · rw[C.map_core z h]
    exact C.sub C.root
  · let Z:↥(closure U\K):=⟨z,subset_closure hz,h⟩
    rw[C.map_inside Z]
    exact C.round_inside _ _ ⟨(C.collar.symm Z).1.2.1.le,actual_inside_rad_lt C hz⟩

theorem actual_map_mem_iff(z:ℂ):C.map z∈U↔z∈U:=by
  constructor
  · intro h
    by_contra hn
    exact hn (C.map_outer z hn▸h)
  · exact actual_map_in C

theorem actual_map_eq_x_iff(z:ℂ):C.map z=C.x↔z∈K:=by
  constructor
  · intro h
    by_contra hn
    have hU:z∈U:=(actual_map_mem_iff C z).1 (h.symm▸C.sub C.root)
    let Z:↥(closure U\K):=⟨z,subset_closure hU,hn⟩
    have he:C.round (C.collar.symm Z).1 (C.collar.symm Z).2=C.x:=(C.map_inside Z).symm.trans h
    have hN:=congrArg (fun w=>‖C.β.symm w‖) he
    rw[C.round_norm _ _ (C.collar.symm Z).1.2.1.le] at hN
    have he0:‖C.β.symm C.x‖=0:=by simp[Data.x]
    rw[he0] at hN
    exact (C.collar.symm Z).1.2.1.ne' hN
  · exact C.map_core z

theorem actual_map_fiber (z w:ℂ):C.map z=C.map w↔z=w∨(z∈K∧w∈K):=by
  constructor
  · intro he
    by_cases hz:z∈K
    · exact Or.inr ⟨hz,(actual_map_eq_x_iff C w).1 (he.symm.trans (C.map_core z hz))⟩
    · have hw:w∉K:=fun h=>hz ((actual_map_eq_x_iff C z).1 (he.trans (C.map_core w h)))
      left
      by_cases hU:z∈U
      · have hWU:w∈U:=(actual_map_mem_iff C w).1 (he▸actual_map_in C hU)
        let Z:↥(closure U\K):=⟨z,subset_closure hU,hz⟩
        let W:↥(closure U\K):=⟨w,subset_closure hWU,hw⟩
        have hEq:C.inside Z=C.inside W:=(C.map_inside Z).symm.trans (he.trans (C.map_inside W))
        obtain ⟨ht,hu⟩:=C.round_injective _ _ _ _
          (C.collar.symm Z).1.2.1 (C.collar.symm W).1.2.1 hEq
        exact congrArg Subtype.val (C.collar.symm.injective (Prod.ext (Subtype.ext ht) hu))
      · have hW:w∉U:=fun h=>hU ((actual_map_mem_iff C z).1 (he.symm▸actual_map_in C h))
        rw[C.map_outer z hU,C.map_outer w hW] at he
        exact he
  · rintro (rfl|⟨hz,hw⟩)
    · rfl
    · rw[C.map_core z hz,C.map_core w hw]

theorem actual_map_surj:Surjective C.map:=by
  intro w
  by_cases hU:w∈U
  · by_cases h:w=C.x
    · exact ⟨C.x,(C.map_core C.x C.root).trans h.symm⟩
    · let z:=C.β.symm w
      have hz0:z≠0:=fun he=>h (C.β.symm.injective (he.trans (C.β.symm_apply_apply 0).symm))
      have ht:‖z‖<1:=by
        obtain ⟨v,hv,he⟩:=C.disk▸hU
        have hvz:v=z:=by dsimp[z];rw[←he,C.β.symm_apply_apply]
        rw[←hvz];exact mem_ball_zero_iff.1 hv
      let s:↥(Ioc (0:ℝ) 1):=⟨‖z‖,norm_pos_iff.2 hz0,ht.le⟩
      let a:ℂ:=z/(‖z‖:ℂ)
      have ha:‖a‖=1:=by dsimp[a];rw[norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.2 hz0)]
      let u:↥(frontier U):=⟨C.β a,C.frontier_disk.symm▸mem_image_of_mem C.β (mem_sphere_zero_iff_norm.2 ha)⟩
      let q:=C.collar (s,u)
      refine ⟨q,?_⟩
      rw[C.map_inside q]
      change C.round (C.collar.symm (C.collar (s,u))).1 (C.collar.symm (C.collar (s,u))).2=w
      rw[C.collar.symm_apply_apply]
      unfold Data.round
      change C.β ((‖z‖:ℂ)*C.β.symm (C.β a))=w
      rw[C.β.symm_apply_apply]
      have hn:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.2 hz0
      rw[show (‖z‖:ℂ)*a=z by dsimp[a];field_simp, C.β.apply_symm_apply]
  · exact ⟨w,C.map_outer w hU⟩

theorem actual_map_proper:IsProperMap C.map:=by
  refine isProperMap_iff_isCompact_preimage.2 ⟨C.map_continuous,?_⟩
  intro A hA
  have hB:IsCompact (A∪closure U):=hA.union C.compact_closed
  refine hB.of_isClosed_subset (hA.isClosed.preimage C.map_continuous) ?_
  intro z hz
  by_cases he:z∈U
  · exact Or.inr (subset_closure he)
  · left
    simpa only[mem_preimage,C.map_outer z he] using hz

/-- The literal map is an actual one-core plane collapse, with the
selected root mark and identity outside its actual host. -/
def actual_local_collapse_data:CollapseData (fun _:Fin 1=>K):=
  ⟨C.map,actual_map_proper C,actual_map_surj C,fun z w=>by
    rw[actual_map_fiber C];simp only[Fin.exists_fin_one]⟩

end GeneralMultibrot.ActualPrimitiveLocalCollapseMap
