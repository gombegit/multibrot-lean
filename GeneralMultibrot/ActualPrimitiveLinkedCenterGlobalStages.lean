/- The genuine linked-center square yields three global moving root
stages. Intermediate parameters need not be centers; top-edge index p
is the actual terminal critical-orbit mark, not an assumed zero. -/
module
public import GeneralMultibrot.ActualPrimitiveGlobalMovingRootLift
public import GeneralMultibrot.ActualPrimitiveLinkedMotionBuild

@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedMotionBuild
open GeneralMultibrot.ActualPrimitiveLinkedRootChain
open GeneralMultibrot.ActualPrimitiveGlobalMovingRootLift
namespace GeneralMultibrot.ActualPrimitiveLinkedCenterGlobalStages
set_option maxHeartbeats 6000000
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1

structure Stage (d p:ℕ) (a:ℂ) (b:ℝ→ℂ) (H:ℝ × ℂ→ℂ) where
  R : ℝ × ℂ → ℂ
  S : ℝ × ℂ → ℂ
  Rc:ContinuousOn R (I×ˢuniv)
  Sc:ContinuousOn S (I×ˢuniv)
  R0:∀t∈I,R (t,0)=0
  S0:∀t∈I,S (t,0)=0
  eq:∀t∈I,∀z,criticalIter d (b t) (R (t,z))=H (t,criticalIter d a z)
  left:∀t∈I,∀z,S (t,R (t,z))=z
  right:∀t∈I,∀z,R (t,S (t,z))=z
  mark:∀t∈I,∀j<p,R (t,criticalOrbit d a j)=criticalOrbit d (b t) j

theorem actual_linked_center_stage {d p:ℕ}(hd:0<d) (hp:1<p){a:ℂ}
    {b:ℝ→ℂ}(hb:ContinuousOn b I)
    {H L:ℝ × ℂ→ℂ}(hH:ContinuousOn H (I×ˢuniv)) (hL:ContinuousOn L (I×ˢuniv))
    (hHL:∀t∈I,∀z,L (t,H (t,z))=z) (hHR:∀t∈I,∀z,H (t,L (t,z))=z)
    (hMark:∀t∈I,∀j:ℕ,0<j→j≤p→H (t,criticalOrbit d a j)=criticalOrbit d (b t) j)
    (hAvoid:∀t∈I,∀j:ℕ,0<j→j<p→criticalOrbit d (b t) j≠0)
    {J J':ℂ→ℂ}(hJ:Continuous J) (hJ':Continuous J') (hJ0:J 0=0) (hJ'0:J' 0=0)
    (hJL:∀z,J' (J z)=z) (hJR:∀z,J (J' z)=z)
    (hInit:∀z,criticalIter d (b 0) (J z)=H (0,criticalIter d a z))
    (hInitMark:∀j<p,J (criticalOrbit d a j)=criticalOrbit d (b 0) j):
    ∃A:Stage d p a b H,(∀z,A.R (0,z)=J z)∧(∀z,A.S (0,z)=J' z):=by
  have hCritical:∀t∈I,H (t,a)=b t:=by
    intro t ht
    simpa only[criticalOrbit_one_of_pos hd] using hMark t ht 1 (by omega) (by omega)
  obtain ⟨R,S,hRc,hSc,hR0,hS0,hRE,hSE,hLeft,hRight,hRs,hSs⟩:=
    actual_global_moving_root_homeomorphisms (a:=fun _=>a) hd continuousOn_const hb hH hL
      hHL hHR hCritical hJ hJ' hJ0 hJ'0 hJL hJR hInit
  have hMarks:∀t∈I,∀j<p,R (t,criticalOrbit d a j)=criticalOrbit d (b t) j:=by
    intro t ht j hj
    let z:=criticalOrbit d a j
    let g:ℝ × ℂ→ℂ:=fun q=>H (q.1,criticalIter d a q.2)
    let w:ℝ→ℂ:=fun u=>criticalOrbit d (b u) j
    have hW:∀u∈I,criticalIter d (b u) (w u)=g (u,z):=by
      intro u hu
      dsimp[w,g,z,criticalIter]
      rw[←criticalOrbit_succ,←criticalOrbit_succ,hMark u hu (j+1) (by omega) (by omega)]
    have hz:R (0,z)=w 0:=(hRs _).trans (hInitMark j hj)
    have hCases:(z=0∧∀u∈I,w u=0)∨(∀u∈I,w u≠0):=by
      by_cases he:j=0
      · left;subst j;simp[z,w]
      · exact Or.inr (fun u hu=>hAvoid u hu j (Nat.pos_of_ne_zero he) hj)
    exact actual_global_root_preserves_mark (g:=g) (w:=w) (z:=z) hd hRc hR0 (fun u hu=>hRE u hu z)
      ((continuous_criticalOrbit d j).continuousOn.comp hb (fun u hu=>mem_univ _))
      hW hz hCases t ht
  exact ⟨⟨R,S,hRc,hSc,hR0,hS0,hRE,hLeft,hRight,hMarks⟩,hRs,hSs⟩

/-- The three stages have literally matching lifted endpoints; no
new arbitrary root or arbitrary isotopy is chosen between stages. -/
theorem actual_linked_center_global_stages {d p:ℕ}(hd:0<d) (hp:1<p)
    {a c:ℂ}{V:Set ℂ}(ha:criticalOrbit d a p=0) (hc:criticalOrbit d c p=0)
    (hL:Linked d p c V a) (E:ℂ≃ₜ↥V) (h0:0∈V)
    (hAvoid:∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉V):
    ∃M:Motion d p a c,
      ∃A:Stage d p a (fun _=>a) (fun q=>M.Θ ((1,q.1),q.2)),
      ∃B:Stage d p a (fun t=>M.cc (1-t)) (fun q=>M.Θ ((1-q.1,1),q.2)),
      ∃C:Stage d p a (fun _=>c) (fun q=>M.Θ ((0,1-q.1),q.2)),
      (∀z,A.R (0,z)=z)∧
      (∀z,B.R (0,z)=A.R (1,z))∧
      (∀z,C.R (0,z)=B.R (1,z))∧
      (∀t∈I,M.Γ (0,t)=0):=by
  have hConfig:Config d p c:=by
    obtain ⟨γ,hγ,hJ⟩:=hL
    exact hJ.target_mem.1
  have hConfigA:Config d p a:=by
    obtain ⟨γ,hγ,hJ⟩:=hL
    exact hJ.source_mem.1
  let γ₀:C(unitInterval,ℂ):=ContinuousMap.const unitInterval 0
  have hγ:(c,γ₀)∈MarkedPaths d p:=by
    refine ⟨hConfig,rfl,?_,?_⟩
    · simpa[γ₀] using hc.symm
    · intro t i hi he
      exact hAvoid i hi (by simpa[γ₀,←he] using h0)
  have hγV:range γ₀⊆V:=by rintro _ ⟨t,rfl⟩;exact h0
  obtain ⟨M,hEnd⟩:=actual_linked_motion (by omega : 0<p) hL E hAvoid γ₀ hγ hγV
  have h0I:(0:ℝ)∈I:=by simp
  have h1I:(1:ℝ)∈I:=by simp
  have hRev(t:ℝ) (ht:t∈I):1-t∈I:=⟨by linarith[ht.2],by linarith[ht.1]⟩
  have hEnd0:∀t∈I,M.Γ (0,t)=0:=by intro t ht;simpa[γ₀] using hEnd t ht
  have hOldNe:∀j:ℕ,0<j→j<p→criticalOrbit d a j≠0:=by
    intro j hj hjp he
    exact hConfigA.1 ⟨j,hjp⟩ ⟨0,by omega⟩
      (fun he' => (Nat.ne_of_gt hj) (congrArg Fin.val he')) (by simpa using he)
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
  exact ⟨M,A,B,C,hAs,hBs,hCs,hEnd0⟩

end GeneralMultibrot.ActualPrimitiveLinkedCenterGlobalStages
