/- Actual three global root stages for a prescribed smooth (or
ordinary) literal linked motion; the same Motion is retained. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedCenterGlobalStages

@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedRootChain
open GeneralMultibrot.ActualPrimitiveLinkedCenterGlobalStages
namespace GeneralMultibrot.ActualPrimitiveCenterStagesFromMotion
set_option maxHeartbeats 6000000
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1

theorem actual_center_global_stages_from_motion {d p:ℕ}(hd:0<d) (hp:1<p)
    {a c:ℂ}(ha:criticalOrbit d a p=0) (hc:criticalOrbit d c p=0)
    (M:Motion d p a c) (hEnd0:∀t∈I,M.Γ (0,t)=0)
    (hOldNe:∀j:ℕ,0<j→j<p→criticalOrbit d a j≠0):
      ∃A:Stage d p a (fun _=>a) (fun q=>M.Θ ((1,q.1),q.2)),
      ∃B:Stage d p a (fun t=>M.cc (1-t)) (fun q=>M.Θ ((1-q.1,1),q.2)),
      ∃C:Stage d p a (fun _=>c) (fun q=>M.Θ ((0,1-q.1),q.2)),
      (∀z,A.R (0,z)=z)∧
      (∀z,B.R (0,z)=A.R (1,z))∧
      (∀z,C.R (0,z)=B.R (1,z)):=by
  have h0I:(0:ℝ)∈I:=by simp
  have h1I:(1:ℝ)∈I:=by simp
  have hRev(t:ℝ) (ht:t∈I):1-t∈I:=⟨by linarith[ht.2],by linarith[ht.1]⟩
  have hNewNe:∀s∈I,∀j:ℕ,0<j→j<p→criticalOrbit d (M.cc s) j≠0:=by
    intro s hs j hj hjp he
    have h1:=M.marks s hs 0 h0I j hj hjp
    have hz:=M.zero s hs 0 h0I
    rw[M.γ0 s hs] at hz
    exact hOldNe j hj hjp (M.inj s 0 (h1.trans (he.trans hz.symm)))
  let H₁:ℝ × ℂ→ℂ:=fun q=>M.Θ ((1,q.1),q.2)
  let L₁:ℝ × ℂ→ℂ:=fun q=>M.J ((1,q.1),q.2)
  have hMarks₁:∀t∈I,∀j:ℕ,0<j→j≤p→H₁ (t,criticalOrbit d a j)=criticalOrbit d a j:=by
    intro t ht j hj hjp
    by_cases he:j=p
    · subst j;rw[ha];change M.Θ ((1,t),0)=0
      rw[M.zero 1 h1I t ht,M.γconst t ht]
    · have h:=M.marks 1 h1I t ht j hj (lt_of_le_of_ne hjp he)
      simpa[H₁,M.cc1] using h
  obtain ⟨A,hAs,hAs'⟩:=actual_linked_center_stage hd hp
    (b:=fun _=>a) continuousOn_const
    (H:=H₁) (L:=L₁) (M.ΘCont.comp (by fun_prop)).continuousOn (M.JCont.comp (by fun_prop)).continuousOn
    (fun t ht z=>M.left 1 t z) (fun t ht z=>M.right 1 t z)
    hMarks₁ (fun t ht=>hOldNe)
    (J:=id) (J':=id) continuous_id continuous_id rfl rfl (fun _=>rfl) (fun _=>rfl)
    (fun z=>by change criticalIter d a z=M.Θ ((1,0),criticalIter d a z);rw[M.base])
    (fun j hj=>rfl)
  let H₂:ℝ × ℂ→ℂ:=fun q=>M.Θ ((1-q.1,1),q.2)
  let L₂:ℝ × ℂ→ℂ:=fun q=>M.J ((1-q.1,1),q.2)
  let b₂:ℝ→ℂ:=fun t=>M.cc (1-t)
  have hMarks₂:∀t∈I,∀j:ℕ,0<j→j≤p→H₂ (t,criticalOrbit d a j)=criticalOrbit d (b₂ t) j:=by
    intro t ht j hj hjp
    by_cases he:j=p
    · subst j;rw[ha];change M.Θ ((1-t,1),0)=criticalOrbit d (M.cc (1-t)) p
      rw[M.zero (1-t) (hRev t ht) 1 h1I,M.γ1 (1-t) (hRev t ht)]
    · exact M.marks (1-t) (hRev t ht) 1 h1I j hj (lt_of_le_of_ne hjp he)
  have hAc:Continuous (fun z=>A.R (1,z)):=continuousOn_univ.1
    (A.Rc.comp (by fun_prop) (fun z hz=>⟨h1I,hz⟩))
  have hAsc:Continuous (fun z=>A.S (1,z)):=continuousOn_univ.1
    (A.Sc.comp (by fun_prop) (fun z hz=>⟨h1I,hz⟩))
  obtain ⟨B,hBs,hBs'⟩:=actual_linked_center_stage hd hp
    (b:=b₂) (M.ccCont.comp (by fun_prop)).continuousOn
    (H:=H₂) (L:=L₂) (M.ΘCont.comp (by fun_prop)).continuousOn (M.JCont.comp (by fun_prop)).continuousOn
    (fun t ht z=>M.left (1-t) 1 z) (fun t ht z=>M.right (1-t) 1 z)
    hMarks₂ (fun t ht=>hNewNe (1-t) (hRev t ht))
    hAc hAsc (A.R0 1 h1I) (A.S0 1 h1I) (A.left 1 h1I) (A.right 1 h1I)
    (fun z=>by simpa[b₂,H₂,H₁,M.cc1] using A.eq 1 h1I z)
    (fun j hj=>by simpa[b₂,M.cc1] using A.mark 1 h1I j hj)
  let H₃:ℝ × ℂ→ℂ:=fun q=>M.Θ ((0,1-q.1),q.2)
  let L₃:ℝ × ℂ→ℂ:=fun q=>M.J ((0,1-q.1),q.2)
  have hMarks₃:∀t∈I,∀j:ℕ,0<j→j≤p→H₃ (t,criticalOrbit d a j)=criticalOrbit d c j:=by
    intro t ht j hj hjp
    by_cases he:j=p
    · subst j;rw[ha,hc];change M.Θ ((0,1-t),0)=0
      rw[M.zero 0 h0I (1-t) (hRev t ht),hEnd0 (1-t) (hRev t ht)]
    · simpa[H₃,M.cc0] using M.marks 0 h0I (1-t) (hRev t ht) j hj (lt_of_le_of_ne hjp he)
  have hBc:Continuous (fun z=>B.R (1,z)):=continuousOn_univ.1
    (B.Rc.comp (by fun_prop) (fun z hz=>⟨h1I,hz⟩))
  have hBsc:Continuous (fun z=>B.S (1,z)):=continuousOn_univ.1
    (B.Sc.comp (by fun_prop) (fun z hz=>⟨h1I,hz⟩))
  obtain ⟨C,hCs,hCs'⟩:=actual_linked_center_stage hd hp
    (b:=fun _=>c) continuousOn_const
    (H:=H₃) (L:=L₃) (M.ΘCont.comp (by fun_prop)).continuousOn (M.JCont.comp (by fun_prop)).continuousOn
    (fun t ht z=>M.left 0 (1-t) z) (fun t ht z=>M.right 0 (1-t) z)
    hMarks₃ (fun t ht j hj hjp=>by simpa[M.cc0] using hNewNe 0 h0I j hj hjp)
    hBc hBsc (B.R0 1 h1I) (B.S0 1 h1I) (B.left 1 h1I) (B.right 1 h1I)
    (fun z=>by simpa[b₂,H₂,H₃,M.cc0] using B.eq 1 h1I z)
    (fun j hj=>by simpa[b₂,M.cc0] using B.mark 1 h1I j hj)
  exact ⟨A,B,C,hAs,hBs,hCs⟩


end GeneralMultibrot.ActualPrimitiveCenterStagesFromMotion
