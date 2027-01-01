/- The asymptotic tangent-one property is stable under the literal
finite concatenations of relative marked isotopies and under the
actual compactly supported global configuration motions. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
public import GeneralMultibrot.ActualPrimitiveRelativeIsotopyComposition
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function
open Filter hiding join
open GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
open GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
open GeneralMultibrot.ActualPrimitiveRelativeIsotopyComposition
namespace GeneralMultibrot.ActualPrimitiveMarkedTangentComposition
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation "I" => Icc (0:ℝ) 1

theorem actual_uniform_tangent_of_far_identity {H:ℝ × ℂ→ℂ}{R:ℝ}
    (hH:∀t∈I,∀z:ℂ,R≤‖z‖→H (t,z)=z):UniformTangentOne H:=by
  intro ε hε
  let S:=max 1 R
  refine ⟨S,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro t ht z hz
  have hz0:z≠0:=norm_ne_zero_iff.1 (ne_of_gt (zero_lt_one.trans ((le_max_left _ _).trans_lt hz)))
  rw[hH t ht z ((le_max_right _ _).trans hz.le),div_self hz0,sub_self,norm_zero]
  exact hε

theorem actual_tangent_id:TangentOne (id:ℂ→ℂ):=by
  exact actual_uniform_tangent_one_slice
    (H:=fun q:ℝ × ℂ=>q.2) (actual_uniform_tangent_of_far_identity (R:=1) (fun _ _ _ _=>rfl))
    (show (0:ℝ)∈I by simp)

theorem actual_uniform_tangent_far_postcompose {H L:ℝ × ℂ→ℂ}{R:ℝ}
    (hH:UniformTangentOne H)(hL:∀t∈I,∀z:ℂ,R≤‖z‖→L (t,z)=z):
    UniformTangentOne (fun q=>L (q.1,H q)):=by
  intro ε hε
  obtain ⟨S,hS,hFar⟩:=hH (min ε (1/2)) (lt_min hε (by norm_num))
  let B:=max S (2*max R 1)
  refine ⟨B,hS.trans_le (le_max_left _ _),?_⟩
  intro t ht z hz
  have hZ:S<‖z‖:=(le_max_left _ _).trans_lt hz
  have hz0:z≠0:=norm_ne_zero_iff.1 (ne_of_gt (hS.trans hZ))
  have hErr:=hFar t ht z hZ
  have hNear:‖H (t,z)/z-1‖<1/2:=hErr.trans_le (min_le_right _ _)
  have hN:1≤‖H (t,z)/z‖+‖H (t,z)/z-1‖:=by
    have h:=norm_sub_le (H (t,z)/z) (H (t,z)/z-1)
    simpa using h
  have hHalf:1/2<‖H (t,z)/z‖:=by linarith
  have hLower:‖z‖/2<‖H (t,z)‖:=by
    rw[norm_div] at hHalf
    have h:= (lt_div_iff₀ (norm_pos_iff.2 hz0)).1 hHalf
    linarith
  have hLR:R≤‖H (t,z)‖:=by
    have h:2*max R 1<‖z‖:=(le_max_right _ _).trans_lt hz
    linarith[le_max_left R 1]
  change ‖L (t, H (t,z))/z - 1‖ < ε
  rw[hL t ht _ hLR]
  exact hErr.trans_le (min_le_left _ _)

theorem actual_uniform_tangent_join {H J:ℝ × ℂ→ℂ}
    (hH:UniformTangentOne H)(hJ:UniformTangentOne J):
    UniformTangentOne (join H J):=by
  intro ε hε
  obtain ⟨r,hr,hH'⟩:=hH ε hε
  obtain ⟨s,hs,hJ'⟩:=hJ ε hε
  refine ⟨max r s,hr.trans_le (le_max_left _ _),?_⟩
  intro t ht z hz
  by_cases h:t≤1/2
  · have hI:2*t∈I:=⟨by linarith[ht.1],by linarith⟩
    simpa only [join,h,ite_eq_left,ite_eq_right,not_false_eq_true] using hH' (2*t) hI z ((le_max_left _ _).trans_lt hz)
  · have hI:2*t-1∈I:=⟨by linarith[lt_of_not_ge h],by linarith[ht.2]⟩
    simpa only [join,h,ite_eq_left,ite_eq_right,not_false_eq_true] using hJ' (2*t-1) hI z ((le_max_right _ _).trans_lt hz)

def markedRelativeTrans {d:ℕ}{a c:ℂ}{H J K:ℂ→ℂ}
    (A:Relative d a c H J)(B:Relative d a c J K):Relative d a c H K:=by
  have hSeam:∀z,A.P (1,z)=B.P (0,z):=fun z=>(A.finish z).trans (B.start z).symm
  have hSeamQ:∀z,A.Q (1,z)=B.Q (0,z):=by
    intro z
    calc
      A.Q (1,z)=B.Q (0,B.P (0,A.Q (1,z))):=(B.left 0 (by simp) _).symm
      _=B.Q (0,A.P (1,A.Q (1,z))):=by rw[hSeam]
      _=B.Q (0,z):=by rw[A.right 1 (by simp)]
  let P:=join A.P B.P
  let Q:=join A.Q B.Q
  have hL(t:ℝ)(ht:t∈I)(h:t≤1/2):2*t∈I:=⟨by linarith[ht.1],by linarith⟩
  have hR(t:ℝ)(ht:t∈I)(h:¬t≤1/2):2*t-1∈I:=⟨by linarith[lt_of_not_ge h],by linarith[ht.2]⟩
  refine ⟨P,Q,join_cont A.Pc B.Pc hSeam,join_cont A.Qc B.Qc hSeamQ,?_,?_,?_,?_,?_⟩
  · intro t ht z
    by_cases h:t≤1/2
    · simpa only [P,Q,join,h,ite_eq_left,ite_eq_right,not_false_eq_true] using A.left (2*t) (hL t ht h) z
    · simpa only [P,Q,join,h,ite_eq_left,ite_eq_right,not_false_eq_true] using B.left (2*t-1) (hR t ht h) z
  · intro t ht z
    by_cases h:t≤1/2
    · simpa only [P,Q,join,h,ite_eq_left,ite_eq_right,not_false_eq_true] using A.right (2*t) (hL t ht h) z
    · simpa only [P,Q,join,h,ite_eq_left,ite_eq_right,not_false_eq_true] using B.right (2*t-1) (hR t ht h) z
  · intro z;simpa[P,join] using A.start z
  · intro z;norm_num [P,join]; exact B.finish z
  · intro t ht j
    by_cases h:t≤1/2
    · simpa only [P,join,h,ite_eq_left,ite_eq_right,not_false_eq_true] using A.marks (2*t) (hL t ht h) j
    · simpa only [P,join,h,ite_eq_left,ite_eq_right,not_false_eq_true] using B.marks (2*t-1) (hR t ht h) j

def markedRelativeLeftComp {d:ℕ}{a b c:ℂ}{H J F G:ℂ→ℂ}
    (A:Relative d a b H J)(hF:Continuous F)(hG:Continuous G)
    (hL:∀z,G (F z)=z)(hR:∀z,F (G z)=z)
    (hM:∀j,F (criticalOrbit d b j)=criticalOrbit d c j):
    Relative d a c (F∘H) (F∘J):=by
  let P:ℝ × ℂ→ℂ:=fun q=>F (A.P q)
  let Q:ℝ × ℂ→ℂ:=fun q=>A.Q (q.1,G q.2)
  refine ⟨P,Q,hF.comp_continuousOn A.Pc,
    A.Qc.comp (continuousOn_fst.prodMk (hG.comp_continuousOn continuousOn_snd))
      (fun q hq=>⟨hq.1,mem_univ _⟩),?_,?_,?_,?_,?_⟩
  · intro t ht z;change A.Q (t,G (F (A.P (t,z))))=z;rw[hL,A.left t ht]
  · intro t ht z;change F (A.P (t,A.Q (t,G z)))=z;rw[A.right t ht,hR]
  · intro z;change F (A.P (0,z))=F (H z);rw[A.start]
  · intro z;change F (A.P (1,z))=F (J z);rw[A.finish]
  · intro t ht j;change F (A.P (t,criticalOrbit d a j))=_;rw[A.marks t ht,hM]


end GeneralMultibrot.ActualPrimitiveMarkedTangentComposition
