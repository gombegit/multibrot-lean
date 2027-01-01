/- Genuine exact CENTER uniqueness, retaining the actual exterior tangent from the smooth actual linked
motion and checked QC analytic machinery. This is the direct
unicritical substitute for importing Thurston uniqueness. -/
module
public import GeneralMultibrot.ActualPrimitiveSmoothLinkedMotion
public import GeneralMultibrot.ActualPrimitiveCenterStagesFromMotion
public import GeneralMultibrot.ActualPrimitiveRelativeIsotopyComposition
public import GeneralMultibrot.ActualPrimitiveCenterQCPullbackRigidity
public import GeneralMultibrot.ActualPrimitiveLinkedCenterKernelRigidity
public import GeneralMultibrot.ActualPrimitiveCenterMarkedQCExact
public import GeneralMultibrot.ActualPrimitiveMarkedTangentComposition

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedRootChain
open GeneralMultibrot.ActualPrimitiveSmoothLinkedMotion
open GeneralMultibrot.ActualPrimitiveLinkedCenterGlobalStages
open GeneralMultibrot.ActualPrimitiveCenterStagesFromMotion
open GeneralMultibrot.ActualPrimitiveRelativeIsotopyComposition
open GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
open GeneralMultibrot.ActualPrimitiveCenterQCPullbackRigidity
open GeneralMultibrot.ActualPrimitiveLinkedCenterKernelRigidity
open GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
open GeneralMultibrot.ActualPrimitiveMarkedTangentComposition
open GeneralMultibrot.ActualPrimitiveCenterMarkedQCExact
namespace GeneralMultibrot.ActualPrimitiveLinkedCenterExactRigidity
set_option maxHeartbeats 7500000
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1

theorem actual_linked_center_exact_rigidity {d p:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:IsCenter d a p)(hc:IsCenter d c p)
    {V:Set ℂ}(hL:Linked d p c V a)(E:ℂ≃ₜ↥V)(h0:0∈V)
    (hAvoid:∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉V):
    c=a:=by
  have hp:0<p:=ha.periodic.1
  have hpa:criticalOrbit d a p=0:=ha.periodic.2
  have hpc:criticalOrbit d c p=0:=hc.periodic.2
  by_cases hp1:p=1
  · have ha0:a=0:=by simpa only[hp1,criticalOrbit_one_of_pos (by omega : 0<d)] using hpa
    have hc0:c=0:=by simpa only[hp1,criticalOrbit_one_of_pos (by omega : 0<d)] using hpc
    exact hc0.trans ha0.symm
  have hp2:1<p:=by omega
  have hd0:0<d:=by omega
  have hCfg:Config d p c:=by
    obtain ⟨γ,hγ,hJ⟩:=hL;exact hJ.target_mem.1
  have hCfgA:Config d p a:=by
    obtain ⟨γ,hγ,hJ⟩:=hL;exact hJ.source_mem.1
  have hNonA:∀j:ℕ,0<j→j<p→criticalOrbit d a j≠0:=by
    intro j hj hjp he
    exact hCfgA.1 ⟨j,hjp⟩ ⟨0,hp⟩
      (fun h=>(Nat.ne_of_gt hj) (congrArg Fin.val h)) (by simpa using he)
  have ha0:a≠0:=by simpa only[criticalOrbit_one_of_pos hd0] using hNonA 1 (by omega) hp2
  have hc0:c≠0:=by
    intro he
    exact hCfg.1 ⟨1,hp2⟩ ⟨0,hp⟩ (fun he=>Nat.one_ne_zero (congrArg Fin.val he))
      (by simpa only[criticalOrbit_one_of_pos hd0,criticalOrbit_zero] using he)
  let γ₀:C(unitInterval,ℂ):=ContinuousMap.const unitInterval 0
  have hγ:(c,γ₀)∈MarkedPaths d p:=by
    refine ⟨hCfg,rfl,?_,?_⟩
    · simpa[γ₀] using hpc.symm
    · intro t i hi he;exact hAvoid i hi (by simpa[γ₀,←he] using h0)
  have hγV:range γ₀⊆V:=by rintro _ ⟨t,rfl⟩;exact h0
  obtain ⟨M,hEnd,hQC,hGerm,R,hR,hFar⟩:=actual_smooth_linked_motion hp hL E hAvoid γ₀ hγ hγV
  have hEnd0:∀t∈I,M.Γ (0,t)=0:=by intro t ht;simpa[γ₀] using hEnd t ht
  obtain ⟨A,B,D,hAs,hBs,hDs⟩:=actual_center_global_stages_from_motion hd0 hp2 hpa hpc M hEnd0 hNonA
  have h0I:(0:ℝ)∈I:=by simp
  have h1I:(1:ℝ)∈I:=by simp
  have hA0T:TangentOne (fun z=>A.R (0,z)):=by
    have hEq:(fun z=>A.R (0,z))=id:=funext hAs
    rw[hEq];exact actual_tangent_id
  have hATheta:UniformTangentOne (fun q:ℝ × ℂ=>M.Θ ((1,q.1),q.2)):=
    actual_uniform_tangent_of_far_identity (R:=R) (fun t ht z hz=>(hFar 1 t z hz).1)
  have hAT:UniformTangentOne A.R:=actual_moving_polynomial_lift_uniform_tangent hd0
    (b:=fun _=>a) continuousOn_const hATheta A.Rc hA0T A.eq
  have hB0T:TangentOne (fun z=>B.R (0,z)):=by
    rw[show (fun z=>B.R (0,z))=(fun z=>A.R (1,z)) from funext hBs]
    exact actual_uniform_tangent_one_slice hAT h1I
  have hBTheta:UniformTangentOne (fun q:ℝ × ℂ=>M.Θ ((1-q.1,1),q.2)):=
    actual_uniform_tangent_of_far_identity (R:=R) (fun t ht z hz=>(hFar (1-t) 1 z hz).1)
  have hBT:UniformTangentOne B.R:=actual_moving_polynomial_lift_uniform_tangent hd0
    (b:=fun t=>M.cc (1-t)) (M.ccCont.comp (by fun_prop)).continuousOn hBTheta B.Rc hB0T B.eq
  have hD0T:TangentOne (fun z=>D.R (0,z)):=by
    rw[show (fun z=>D.R (0,z))=(fun z=>B.R (1,z)) from funext hDs]
    exact actual_uniform_tangent_one_slice hBT h1I
  have hDTheta:UniformTangentOne (fun q:ℝ × ℂ=>M.Θ ((0,1-q.1),q.2)):=
    actual_uniform_tangent_of_far_identity (R:=R) (fun t ht z hz=>(hFar 0 (1-t) z hz).1)
  have hDT:UniformTangentOne D.R:=actual_moving_polynomial_lift_uniform_tangent hd0
    (b:=fun _=>c) continuousOn_const hDTheta D.Rc hD0T D.eq
  have hRev(t:ℝ)(ht:t∈I):1-t∈I:=⟨by linarith[ht.2],by linarith[ht.1]⟩
  have hBottom:∀s∈I,∀j<p,M.Θ ((s,0),criticalOrbit d a j)=criticalOrbit d (M.cc s) j:=by
    intro s hs j hj
    by_cases he:j=0
    · subst j;simp only[criticalOrbit_zero];rw[M.zero s hs 0 h0I,M.γ0 s hs]
    · exact M.marks s hs 0 h0I j (Nat.pos_of_ne_zero he) hj
  let H:ℂ→ℂ:=fun z=>M.Θ ((0,0),z)
  let H':ℂ→ℂ:=fun z=>M.J ((0,0),z)
  let J:ℂ→ℂ:=fun z=>D.R (1,z)
  have hHMarks:∀j,H (criticalOrbit d a j)=criticalOrbit d c j:=by
    intro j
    rw[actual_center_orbit_mod hpa j,actual_center_orbit_mod hpc j]
    simpa[H,M.cc0] using hBottom 0 h0I (j%p) (Nat.mod_lt _ hp)
  let P₂:ℝ × ℂ→ℂ:=fun q=>M.J ((1-q.1,0),B.R q)
  let Q₂:ℝ × ℂ→ℂ:=fun q=>B.S (q.1,M.Θ ((1-q.1,0),q.2))
  let P₃:ℝ × ℂ→ℂ:=fun q=>H' (D.R q)
  let Q₃:ℝ × ℂ→ℂ:=fun q=>D.S (q.1,H q.2)
  let AEnd:ℂ→ℂ:=fun z=>A.R (1,z)
  let BEnd:ℂ→ℂ:=fun z=>H' (B.R (1,z))
  let rel₁:Relative d a a id AEnd:=by
    refine ⟨A.R,A.S,A.Rc,A.Sc,A.left,A.right,hAs,fun _=>rfl,?_⟩
    intro t ht j
    rw[actual_center_orbit_mod hpa j]
    exact A.mark t ht (j%p) (Nat.mod_lt _ hp)
  let rel₂:Relative d a a AEnd BEnd:=by
    refine ⟨P₂,Q₂,?_,?_,?_,?_,?_,?_,?_⟩
    · exact M.JCont.comp_continuousOn
        ((by fun_prop : Continuous (fun q:ℝ × ℂ=>(1-q.1,(0:ℝ)))).continuousOn.prodMk B.Rc)
    · exact B.Sc.comp
        (continuousOn_fst.prodMk (M.ΘCont.comp (by fun_prop)).continuousOn)
        (fun q hq=>⟨hq.1,mem_univ _⟩)
    · intro t ht z
      change B.S (t,M.Θ ((1-t,0),M.J ((1-t,0),B.R (t,z))))=z
      rw[M.right,B.left t ht]
    · intro t ht z
      change M.J ((1-t,0),B.R (t,B.S (t,M.Θ ((1-t,0),z))))=z
      rw[B.right t ht,M.left]
    · intro z;dsimp[P₂,AEnd];rw[sub_zero,hBs,M.inv_base]
    · intro z;dsimp[P₂,BEnd,H'];rw[sub_self]
    · intro t ht j
      rw[actual_center_orbit_mod hpa j]
      change M.J ((1-t,0),B.R (t,criticalOrbit d a (j%p)))=criticalOrbit d a (j%p)
      rw[B.mark t ht (j%p) (Nat.mod_lt _ hp),←hBottom (1-t) (hRev t ht) (j%p) (Nat.mod_lt _ hp),M.left]
  let rel₃:Relative d a a BEnd (H'∘J):=by
    refine ⟨P₃,Q₃,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (M.JCont.comp (by fun_prop : Continuous (fun z:ℂ=>(((0:ℝ),(0:ℝ)),z)))).comp_continuousOn D.Rc
    · exact D.Sc.comp
        (continuousOn_fst.prodMk ((M.ΘCont.comp (by fun_prop : Continuous (fun q:ℝ × ℂ=>(((0:ℝ),(0:ℝ)),q.2)))).continuousOn))
        (fun q hq=>⟨hq.1,mem_univ _⟩)
    · intro t ht z;change D.S (t,M.Θ ((0,0),M.J ((0,0),D.R (t,z))))=z;rw[M.right,D.left t ht]
    · intro t ht z;change M.J ((0,0),D.R (t,D.S (t,M.Θ ((0,0),z))))=z;rw[D.right t ht,M.left]
    · intro z;dsimp[P₃,BEnd];rw[hDs]
    · intro z;rfl
    · intro t ht j
      have h:=D.mark t ht (j%p) (Nat.mod_lt _ hp)
      rw[actual_center_orbit_mod hpa j]
      change H' (D.R (t,criticalOrbit d a (j%p)))=criticalOrbit d a (j%p)
      rw[h,←hHMarks (j%p)]
      exact M.left 0 0 _
  have hRel₁T:UniformTangentOne rel₁.P:=hAT
  have hRel₂T:UniformTangentOne rel₂.P:=
    actual_uniform_tangent_far_postcompose (H:=B.R) (L:=fun q=>M.J ((1-q.1,0),q.2))
      hBT (R:=R) (fun t ht z hz=>(hFar (1-t) 0 z hz).2)
  have hRel₃T:UniformTangentOne rel₃.P:=
    actual_uniform_tangent_far_postcompose (H:=D.R) (L:=fun q=>M.J ((0,0),q.2))
      hDT (R:=R) (fun t ht z hz=>(hFar 0 0 z hz).2)
  let rel:=markedRelativeTrans (markedRelativeTrans rel₁ rel₂) rel₃
  have hRelT:UniformTangentOne rel.P:=actual_uniform_tangent_join
    (actual_uniform_tangent_join hRel₁T hRel₂T) hRel₃T
  have hHc:Continuous H:=M.ΘCont.comp (by fun_prop)
  have hH'c:Continuous H':=M.JCont.comp (by fun_prop)
  let rel':Relative d a c (H∘id) (H∘H'∘J):=
    markedRelativeLeftComp rel hHc hH'c (M.left 0 0) (M.right 0 0) hHMarks
  have hEq1:H∘id=H:=rfl
  have hEq2:H∘H'∘J=J:=funext fun z=>M.right 0 0 (J z)
  have hRel'T:UniformTangentOne rel'.P:=actual_uniform_tangent_far_postcompose
    (H:=rel.P) (L:=fun q=>H q.2) hRelT (R:=R) (fun t ht z hz=>(hFar 0 0 z hz).1)
  let relFinal:Relative d a c H J:=
    ⟨rel'.P,rel'.Q,rel'.Pc,rel'.Qc,rel'.left,rel'.right,
      fun z=>by rw[rel'.start,hEq1],fun z=>by rw[rel'.finish,hEq2],rel'.marks⟩
  have hRelFinalT:UniformTangentOne relFinal.P:=hRel'T
  have hEq:∀z,criticalIter d c (J z)=H (criticalIter d a z):=by
    intro z;simpa[J,H] using D.eq 1 h1I z
  obtain ⟨βH,hHqc⟩:=hQC 0 0
  have hJc:Continuous J:=continuousOn_univ.1
    (D.Rc.comp (by fun_prop) (fun z hz=>⟨h1I,hz⟩))
  have hJ0:J 0=0:=D.R0 1 h1I
  have hHVal:H a=c:=by simpa only[criticalOrbit_one_of_pos hd0] using hHMarks 1
  obtain ⟨βJ,hJqc,hJK⟩:=actual_topological_polynomial_lift_qc hd hHqc hHVal hJc hJ0 hEq
  let O:Set ℂ:={z|∃U:Set ℂ,IsOpen U∧z∈U∧DifferentiableOn ℂ H U}
  have hO:IsOpen O:=isOpen_iff_mem_nhds.2 (by
    intro z hz
    obtain ⟨U,hU,hzU,hD⟩:=hz
    exact Filter.mem_of_superset (hU.mem_nhds hzU) (fun w hw=>⟨U,hU,hw,hD⟩))
  have hOH:DifferentiableOn ℂ H O:=by
    intro z hz
    obtain ⟨U,hU,hzU,hD⟩:=hz
    exact (hD.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  have hOM:∀j,criticalOrbit d a j∈O:=by
    intro j
    rw[actual_center_orbit_mod hpa j]
    obtain ⟨u,hu⟩:=hGerm (j%p) (Nat.mod_lt _ hp)
    obtain ⟨U,hEqU,hU,hzU⟩:=_root_.mem_nhds_iff.1 hu
    refine ⟨U,hU,hzU,?_⟩
    exact (show DifferentiableOn ℂ (fun z:ℂ=>z+u) U by fun_prop).congr
      (fun w hw=>hEqU hw)
  have hOF:∀z,R<‖z‖→z∈O:=by
    intro z hz
    let U:Set ℂ:={z|R<‖z‖}
    refine ⟨U,isOpen_lt continuous_const continuous_norm,hz,?_⟩
    exact differentiableOn_id.congr (fun w hw=>(hFar 0 0 w hw.le).1)
  exact actual_center_marked_qc_seed_exact hd ha ha0 hc0 hHqc hJqc hEq relFinal hRelFinalT hO hOH hOM hOF


end GeneralMultibrot.ActualPrimitiveLinkedCenterExactRigidity
