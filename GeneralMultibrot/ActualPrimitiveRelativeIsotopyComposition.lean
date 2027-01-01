/- Concatenation of actual jointly invertible marked ambient isotopies
retaining both forward and inverse trajectories at the genuine seam. -/
module
public import GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback

@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
namespace GeneralMultibrot.ActualPrimitiveRelativeIsotopyComposition
set_option autoImplicit false
set_option maxHeartbeats 4000000
local notation "I" => Icc (0:ℝ) 1

def join (P Q:ℝ × ℂ→ℂ):ℝ × ℂ→ℂ:=fun p=>if p.1≤1/2 then P (2*p.1,p.2) else Q (2*p.1-1,p.2)

theorem join_cont {P Q:ℝ × ℂ→ℂ}(hP:ContinuousOn P (I×ˢuniv))(hQ:ContinuousOn Q (I×ˢuniv))
    (hSeam:∀z,P (1,z)=Q (0,z)):ContinuousOn (join P Q) (I×ˢuniv):=by
  let A:=I×ˢ(univ:Set ℂ)
  have hL:MapsTo (fun p:ℝ × ℂ=>(2*p.1,p.2)) (A∩{p|p.1≤1/2}) A:=by
    intro p hp
    have he:p.1≤1/2:=hp.2
    exact ⟨⟨by dsimp;linarith[hp.1.1.1],by dsimp;linarith⟩,hp.1.2⟩
  have hR:MapsTo (fun p:ℝ × ℂ=>(2*p.1-1,p.2)) (A∩{p|1/2≤p.1}) A:=by
    intro p hp
    have he:1/2≤p.1:=hp.2
    exact ⟨⟨by dsimp;linarith,by dsimp;linarith[hp.1.1.2]⟩,hp.1.2⟩
  unfold join
  apply ContinuousOn.if
  · rintro ⟨t,z⟩ ⟨hz,ht⟩
    have he:t=1/2:=frontier_le_subset_eq (f:=fun p:ℝ × ℂ=>p.1) (g:=fun _=>(1/2:ℝ)) (by fun_prop) (by fun_prop) ht
    subst t;norm_num;exact hSeam z
  · have hC:IsClosed {q:ℝ × ℂ|q.1≤1/2}:=isClosed_le continuous_fst continuous_const
    exact hP.comp (by fun_prop) (fun p hp=>hL ⟨hp.1,hC.closure_eq▸hp.2⟩)
  · have hC:IsClosed {q:ℝ × ℂ|1/2≤q.1}:=isClosed_le continuous_const continuous_fst
    have hs:closure ({q:ℝ × ℂ|q.1≤1/2}ᶜ)⊆{q:ℝ × ℂ|1/2≤q.1}:=
      closure_minimal (fun q h=>by change ¬q.1≤1/2 at h;change 1/2≤q.1;exact (lt_of_not_ge h).le) hC
    exact hQ.comp (by fun_prop) (fun p hp=>hR ⟨hp.1,hs hp.2⟩)

def actual_relative_trans {d:ℕ}{a c:ℂ}{H J K:ℂ→ℂ}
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
    · simpa only [P,Q,join,h,if_pos,if_neg,not_false_eq_true] using A.left (2*t) (hL t ht h) z
    · simpa only [P,Q,join,h,if_pos,if_neg,not_false_eq_true] using B.left (2*t-1) (hR t ht h) z
  · intro t ht z
    by_cases h:t≤1/2
    · simpa only [P,Q,join,h,if_pos,if_neg,not_false_eq_true] using A.right (2*t) (hL t ht h) z
    · simpa only [P,Q,join,h,if_pos,if_neg,not_false_eq_true] using B.right (2*t-1) (hR t ht h) z
  · intro z;simpa[P,join] using A.start z
  · intro z;norm_num [P,join]; exact B.finish z
  · intro t ht j
    by_cases h:t≤1/2
    · simpa only [P,join,h,if_pos,if_neg,not_false_eq_true] using A.marks (2*t) (hL t ht h) j
    · simpa only [P,join,h,if_pos,if_neg,not_false_eq_true] using B.marks (2*t-1) (hR t ht h) j

def actual_relative_left_comp {d:ℕ}{a b c:ℂ}{H J F G:ℂ→ℂ}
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

end GeneralMultibrot.ActualPrimitiveRelativeIsotopyComposition
