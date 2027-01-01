/- Actual inverse of finite relative compact collapse, with its true
ordinary homotopy in the punctured plane and local support. -/
module
public import GeneralMultibrot.ActualPrimitiveRelativePunctureExtrusion
public import GeneralMultibrot.ActualPrimitiveFiniteCollapseEnds
public import GeneralMultibrot.ActualPrimitiveCoherentRootStep
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open Function hiding extend
open scoped Classical
open GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
open GeneralMultibrot.ActualPrimitiveRelativePunctureExtrusion
namespace GeneralMultibrot.ActualPrimitiveRelativeCollapseInverse
end GeneralMultibrot.ActualPrimitiveRelativeCollapseInverse
open GeneralMultibrot.ActualPrimitiveFiniteCollapse GeneralMultibrot.ActualPrimitiveFiniteCollapseEnds
open GeneralMultibrot.ActualPrimitiveMarkedRootStage GeneralMultibrot.ActualPrimitiveCoherentRootStep
namespace GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse.Family
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3400000

variable {n:ℕ}{U K:Fin n→Set ℂ}(F:Family U K)
def nonemptyCore(i:Fin n):(K i).Nonempty:=⟨F.mark i,(F.D i).root⟩
include F in
theorem disjointCore:Pairwise (Disjoint on K):=fun i j hij=>
  (F.host_disjoint hij).mono (F.D i).sub (F.D j).sub

theorem collapse_pt(i:Fin n):F.collapseData.pt F.nonemptyCore i=F.mark i:=by
  change F.map (F.nonemptyCore i).choose=F.mark i
  have hz:=(F.nonemptyCore i).choose_spec
  rw[F.map_on i ((F.D i).sub hz),(F.D i).map_core _ hz]
  rfl

theorem punct_eq:(range (F.collapseData.pt F.nonemptyCore))ᶜ=F.punct:=by
  unfold punct
  congr 1
  exact congrArg range (funext F.collapse_pt)

def E:↥(F.coreᶜ)≃ₜ↥F.punct:=
  (F.collapseData.exteriorHomeo F.nonemptyCore F.disjointCore).trans (Homeomorph.setCongr F.punct_eq)

theorem E_eq(z:↥(F.coreᶜ)):(F.E z:ℂ)=F.map z:=rfl
def sigma(z:ℂ):ℂ:=extend F.E.symm z

theorem sigma_maps:MapsTo F.sigma F.punct F.coreᶜ:=by
  intro z hz
  rw[sigma,extend_at _ hz]
  exact (F.E.symm ⟨z,hz⟩).2

theorem sigma_cont:ContinuousOn F.sigma F.punct:=extend_cont F.E.symm

theorem map_sigma {z:ℂ}(hz:z∈F.punct):F.map (F.sigma z)=z:=by
  unfold sigma
  rw[extend_at _ hz,←F.E_eq,F.E.apply_symm_apply]

theorem sigma_map {z:ℂ}(hz:z∈F.coreᶜ):F.sigma (F.map z)=z:=by
  unfold sigma
  have hP:F.map z∈F.punct:=(F.E ⟨z,hz⟩).2
  rw[extend_at _ hP]
  exact congrArg Subtype.val (F.E.symm_apply_apply ⟨z,hz⟩)

theorem core_compl_sub:F.coreᶜ⊆F.punct:=by
  intro z hz
  rintro ⟨i,hi⟩
  exact hz (mem_iUnion.2 ⟨i,hi▸(F.D i).root⟩)

theorem sigma_off(z:ℂ)(hz:z∉F.host):F.sigma z=z:=by
  have hzP:z∈F.punct:=by rintro ⟨i,hi⟩;exact hz (mem_iUnion.2 ⟨i,hi▸(F.D i).sub (F.D i).root⟩)
  have hzC:z∈F.coreᶜ:=by intro he;obtain ⟨i,hi⟩:=mem_iUnion.1 he;exact hz (mem_iUnion.2 ⟨i,(F.D i).sub hi⟩)
  have hE:=F.sigma_map hzC
  rwa[F.map_off z hz] at hE

theorem sigma_end(i:Fin n):
    GeneralMultibrot.ActualPrimitiveMarkedCollapse.EndTo {F.mark i} (K i) F.sigma:=by
  have h:=actual_collapse_inverse_end F.collapseData F.nonemptyCore F.disjointCore i
  rw[F.collapse_pt i] at h
  intro V hV hKV
  obtain ⟨W,hW,hSub,hMap⟩:=h V hV hKV
  let C:=(range F.mark)\{F.mark i}
  have hC:IsClosed C:=(show C.Finite from (finite_range F.mark).subset sdiff_subset).isClosed
  refine ⟨W∩Cᶜ,hW.inter hC.isOpen_compl,?_,?_⟩
  · intro z hz
    exact ⟨hSub hz,fun hn=>hn.2 hz⟩
  · intro z hz
    have hp:z∈F.punct:=by
      intro h
      exact hz.1.2 ⟨h,hz.2⟩
    have he:z∈(range (F.collapseData.pt F.nonemptyCore))ᶜ:=F.punct_eq.symm▸hp
    have hEq:F.sigma z=GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap.totalHomeo
        (F.collapseData.exteriorHomeo F.nonemptyCore F.disjointCore).symm z:=by
      rw[sigma,extend_at _ hp,GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap.totalHomeo_apply _ he]
      rfl
    rw[hEq]
    exact hMap ⟨hz.1.1,hz.2⟩

theorem actual_inverse_collapse_homotopy:Htp F.punct F.punct id F.sigma:=by
  let H:ℝ × ℂ→ℂ:=fun q=>if ht:q.1∈Icc (0:ℝ) 1 then if hz:q.2∈F.punct then
    F.hom ⟨1-q.1,by linarith[ht.2],by linarith[ht.1]⟩ (F.E.symm ⟨q.2,hz⟩)
    else 0 else 0
  have hCont:ContinuousOn H (Icc 0 1×ˢF.punct):=by
    rw[continuousOn_iff_continuous_restrict]
    let q:↥(Icc (0:ℝ) 1×ˢF.punct)→↥(Icc (0:ℝ) 1)×↥(F.coreᶜ):=fun p=>
      (⟨1-p.val.1,by linarith[p.2.1.2],by linarith[p.2.1.1]⟩,F.E.symm ⟨p.val.2,p.2.2⟩)
    have hq:Continuous q:=((continuous_const.sub (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      (F.E.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    exact (F.hom_continuous.comp hq).congr (fun p=>by
      change F.hom ⟨1-p.val.1,_⟩ (F.E.symm ⟨p.val.2,p.2.2⟩)=H p.val
      simp only[H,dif_pos p.2.1,dif_pos p.2.2])
  refine ⟨H,hCont,?_,?_,?_⟩
  · intro z hz
    simp only[H,dif_pos (show (0:ℝ)∈Icc 0 1 by simp),dif_pos hz,sub_zero]
    rw[F.hom_one]
    simpa only[sigma,extend_at _ hz,id] using F.map_sigma hz
  · intro z hz
    simp only[H,dif_pos (show (1:ℝ)∈Icc 0 1 by simp),dif_pos hz,sub_self]
    rw[F.hom_zero]
    exact (extend_at F.E.symm hz).symm
  · intro q hq
    simp only[H,dif_pos hq.1,dif_pos hq.2]
    exact F.hom_avoids _ _

end GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse.Family
