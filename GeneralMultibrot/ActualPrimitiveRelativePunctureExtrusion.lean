/- Relative outward radial contraction in the actual disjoint
physical host disks around finite punctures. Any two maps of the
punctured plane that fix the exterior of these disks and avoid the
same shifted marked set are homotopic. This is used in §7.5
stage 4; no arbitrary isotopy of compact continua is assumed.
Reconstructed source draft; fresh kernel check pending. -/
module
public import GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
public import GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
open GeneralMultibrot.ActualPrimitiveMarkedRootStage
open GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
namespace GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse.Family
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3900000

variable {n:ℕ}{U K:Fin n→Set ℂ}(F:Family U K)
local notation "I" => ↥(Icc (0:ℝ) 1)
def punct:Set ℂ:=(range F.mark)ᶜ

def localOut(i:Fin n)(t:ℝ)(z:ℂ):ℂ:=
  let v:ℂ:=(F.D i).β.symm z
  (F.D i).β (((1-t)+t/‖v‖) • v)

theorem localOut_cont(i:Fin n):
    ContinuousOn (fun q:ℝ × ℂ=>F.localOut i q.1 q.2) (univ×ˢ(F.punct)):=by
  let v:ℝ × ℂ→ℂ:=fun q=>(F.D i).β.symm q.2
  have hv:Continuous v:=(F.D i).β.symm.continuous.comp continuous_snd
  have h0:∀q∈univ×ˢF.punct,‖v q‖≠0:=by
    intro q hq h
    apply hq.2
    refine ⟨i,?_⟩
    change (F.D i).β 0=q.2
    rw[←norm_eq_zero.1 h,(F.D i).β.apply_symm_apply]
  have ht:ContinuousOn (fun q:ℝ × ℂ=>(1-q.1)+q.1/‖v q‖) (univ×ˢF.punct):=
    (continuousOn_const.sub continuousOn_fst).add (continuousOn_fst.div hv.norm.continuousOn h0)
  exact (F.D i).β.continuous.comp_continuousOn (ht.smul hv.continuousOn)

theorem localOut_norm(i:Fin n){t:ℝ}(ht:t∈Icc 0 1){z:ℂ}(hz:z∈F.punct)
    (hZ:z∈closure (U i)):
    ‖(F.D i).β.symm (F.localOut i t z)‖=(1-t)*‖(F.D i).β.symm z‖+t:=by
  have hn:0<‖(F.D i).β.symm z‖:=by
    apply norm_pos_iff.2
    intro he
    apply hz
    exact ⟨i,by change (F.D i).β 0=z;rw[←he,(F.D i).β.apply_symm_apply]⟩
  unfold localOut
  rw[(F.D i).β.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (add_nonneg (sub_nonneg.2 ht.2) (div_nonneg ht.1 hn.le)),add_mul,div_mul_cancel₀ _ hn.ne']

theorem localOut_closed(i:Fin n){t:ℝ}(ht:t∈Icc 0 1){z:ℂ}(hz:z∈F.punct)
    (hZ:z∈closure (U i)):F.localOut i t z∈closure (U i):=by
  have hr:‖(F.D i).β.symm z‖≤1:=by
    rw[(F.D i).closed_disk] at hZ
    obtain ⟨v,hv,he⟩:=hZ
    rw[←he,(F.D i).β.symm_apply_apply];exact mem_closedBall_zero_iff.1 hv
  rw[(F.D i).closed_disk]
  refine ⟨(F.D i).β.symm (F.localOut i t z),mem_closedBall_zero_iff.2 ?_,(F.D i).β.apply_symm_apply _⟩
  rw[F.localOut_norm i ht hz hZ]
  nlinarith[mul_le_mul_of_nonneg_left hr (sub_nonneg.2 ht.2)]

theorem localOut_ne_mark(i:Fin n){t:ℝ}(ht:t∈Icc 0 1){z:ℂ}(hz:z∈F.punct)
    (hZ:z∈closure (U i)):F.localOut i t z≠F.mark i:=by
  intro he
  have hn:0<‖(F.D i).β.symm z‖:=by
    apply norm_pos_iff.2
    intro he'
    exact hz ⟨i,by change (F.D i).β 0=z;rw[←he',(F.D i).β.apply_symm_apply]⟩
  have h:0<(1-t)*‖(F.D i).β.symm z‖+t:=by
    by_cases ht0:t=0
    · simpa[ht0] using hn
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hn.le) (lt_of_le_of_ne ht.1 (Ne.symm ht0))
  have hEq:=F.localOut_norm i ht hz hZ
  rw[he,Family.mark,GeneralMultibrot.ActualPrimitiveLocalCollapse.Data.x,(F.D i).β.symm_apply_apply,norm_zero] at hEq
  linarith

theorem localOut_zero(i:Fin n)(z:ℂ):F.localOut i 0 z=z:=by
  simp[localOut,(F.D i).β.apply_symm_apply]

theorem localOut_frontier(i:Fin n)(t:ℝ){z:ℂ}(hz:z∈frontier (U i)):
    F.localOut i t z=z:=by
  have he:= (F.D i).unit ⟨z,hz⟩
  simp only[localOut,he,div_one,sub_add_cancel,one_smul,(F.D i).β.apply_symm_apply]

theorem localOut_one(i:Fin n){z:ℂ}(hz:z∈F.punct)(hZ:z∈closure (U i)):
    F.localOut i 1 z∈frontier (U i):=by
  rw[(F.D i).frontier_disk]
  refine ⟨(F.D i).β.symm (F.localOut i 1 z),mem_sphere_zero_iff_norm.2 ?_,(F.D i).β.apply_symm_apply _⟩
  rw[F.localOut_norm i (by simp) hz hZ];simp

def H(q:ℝ × ℂ):ℂ:=if hz:q.2∈F.host then F.localOut (F.chosen q.2 hz) q.1 q.2 else q.2

theorem H_on(i:Fin n)(t:ℝ){z:ℂ}(hz:z∈U i):F.H (t,z)=F.localOut i t z:=by
  have he:z∈F.host:=mem_iUnion.2 ⟨i,hz⟩
  change (if he':z∈F.host then F.localOut (F.chosen z he') t z else z)=_
  rw[dif_pos he]
  have h:F.chosen z he=i:=by
    by_contra hn;exact disjoint_left.1 (F.host_disjoint hn) (F.chosen_mem z he) hz
  rw[h]

theorem H_closure(i:Fin n)(t:ℝ){z:ℂ}(hz:z∈closure (U i)):
    F.H (t,z)=F.localOut i t z:=by
  by_cases he:z∈U i
  · exact F.H_on i t he
  · have hOut:z∉F.host:=by
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      by_cases hji:j=i
      · exact he (hji▸hj)
      · exact disjoint_left.1 (F.separated hji) (subset_closure hj) hz
    have hB:z∈frontier (U i):=⟨hz,fun hi=>he (interior_subset hi)⟩
    change (if h:z∈F.host then F.localOut (F.chosen z h) t z else z)=_
    rw[dif_neg hOut,F.localOut_frontier i t hB]

theorem H_cont:ContinuousOn F.H (Icc 0 1×ˢF.punct):=by
  let S:=Icc (0:ℝ) 1×ˢF.punct
  -- Closed gluing on the actual subtype S (the punctured product).
  apply continuousOn_iff_continuous_restrict.2
  let A(i:Fin n):Set S:={q|q.val.2∈closure (U i)}
  let B:Set S:={q|q.val.2∉F.host}
  let h:S→ℂ:=fun q=>F.H q
  have hA:∀i,IsClosed (A i):=fun i=>isClosed_closure.preimage (continuous_snd.comp continuous_subtype_val)
  have hB:IsClosed B:=(isOpen_iUnion fun i=>(F.D i).open_disk).isClosed_compl.preimage (continuous_snd.comp continuous_subtype_val)
  have h1:∀i,ContinuousOn h (A i):=by
    intro i
    exact ((F.localOut_cont i).comp continuous_subtype_val.continuousOn (fun q _=>⟨mem_univ _,q.2.2⟩)).congr
      (fun q hq=>F.H_closure i q.val.1 hq)
  have h2:ContinuousOn h B:=(continuous_snd.comp continuous_subtype_val).continuousOn.congr (fun q hq=>dif_neg hq)
  have hEq:(⋃i,A i)∪B=univ:=by
    ext q;simp only[mem_union,mem_univ,iff_true]
    by_cases he:q.val.2∈F.host
    · left;obtain ⟨i,hi⟩:=mem_iUnion.1 he;exact mem_iUnion.2 ⟨i,subset_closure hi⟩
    · exact Or.inr he
  exact continuousOn_univ.1 (hEq▸(continuousOn_union_iff_of_isClosed
    (isClosed_iUnion_of_finite hA) hB).2 ⟨actual_continuousOn_finite_closed_union A hA h1,h2⟩)

theorem H_maps:MapsTo F.H (Icc 0 1×ˢF.punct) F.punct:=by
  rintro ⟨t,z⟩ ⟨ht,hz⟩ ⟨i,hi⟩
  by_cases h:z∈F.host
  · obtain ⟨j,hj⟩:=mem_iUnion.1 h
    rw[F.H_on j t hj] at hi
    by_cases he:i=j
    · subst i;exact F.localOut_ne_mark j ht hz (subset_closure hj) hi.symm
    · have hI:F.mark i∈closure (U i):=subset_closure ((F.D i).sub (F.D i).root)
      have hJ:F.mark i∈closure (U j):=by rw[hi];exact F.localOut_closed j ht hz (subset_closure hj)
      exact disjoint_left.1 (F.separated he) hI hJ
  · exact hz ⟨i,hi.trans (dif_neg h)⟩

theorem H_zero(z:ℂ):F.H (0,z)=z:=by
  by_cases h:z∈F.host
  · obtain ⟨i,hi⟩:=mem_iUnion.1 h
    rw[F.H_on i _ hi,F.localOut_zero]
  · exact dif_neg h
theorem H_one_off {z:ℂ}(hz:z∈F.punct):F.H (1,z)∉F.host:=by
  by_cases h:z∈F.host
  · obtain ⟨i,hi⟩:=mem_iUnion.1 h
    rw[F.H_on i _ hi]
    intro hF
    obtain ⟨j,hj⟩:=mem_iUnion.1 hF
    have hB:=F.localOut_one i hz (subset_closure hi)
    by_cases he:i=j
    · subst j;exact hB.2 ((F.D i).open_disk.interior_eq.symm▸hj)
    · exact disjoint_left.1 (F.separated he) hB.1 (subset_closure hj)
  · simpa[H,h] using h

end GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse.Family
namespace GeneralMultibrot.ActualPrimitiveRelativePunctureExtrusion
set_option quotPrecheck false
set_option autoImplicit false
variable {n:ℕ}{U K:Fin n→Set ℂ}(F:Family U K)

theorem actual_relative_puncture_comparison {T:Set ℂ}{f g:ℂ→ℂ}
    (hf:ContinuousOn f F.punct)(hg:ContinuousOn g F.punct)
    (hfT:MapsTo f F.punct T)(hgT:MapsTo g F.punct T)
    (hEqual:EqOn f g F.hostᶜ):Htp F.punct T f g:=by
  let R:ℂ→ℂ:=fun z=>F.H (1,z)
  have hH:Htp F.punct F.punct id R:=⟨F.H,F.H_cont,fun z _=>F.H_zero z,fun _ _=>rfl,F.H_maps⟩
  have h1:=htp_comp_left hH hf hfT
  have h2:=htp_comp_left hH hg hgT
  refine htp_trans (htp_congr h1 (fun _ _=>rfl) (fun _ _=>rfl)) (htp_symm ?_)
  apply htp_congr h2 (fun _ _=>rfl)
  intro z hz
  exact hEqual (F.H_one_off hz)
end GeneralMultibrot.ActualPrimitiveRelativePunctureExtrusion
