/- The four actual moving-parameter root stages of the linked
primitive marking. The stage-4 puncture homotopy is an explicit
input, to be supplied by the physical relative disk construction,
not by any tuning or MLC assertion. Recovered draft. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveMarkedRootStage GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
namespace GeneralMultibrot.ActualPrimitiveLinkedRootChain
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

def oldMarks(d p:ℕ)(c:ℂ):Set ℂ:={z|∀i<p,z≠criticalOrbit d c i}
def newMarks(d p:ℕ)(c:ℂ):Set ℂ:={z|∀i:ℕ,0 < i → i ≤ p → z≠criticalOrbit d c i}

structure Motion (d p:ℕ)(a c:ℂ) where
  cc:ℝ→ℂ
  Γ:ℝ × ℝ→ℂ
  Θ:(ℝ × ℝ) × ℂ→ℂ
  J:(ℝ × ℝ) × ℂ→ℂ
  ccCont:Continuous cc
  ΘCont:Continuous Θ
  JCont:Continuous J
  cc0:cc 0=c
  cc1:cc 1=a
  γ0:∀s∈Icc (0:ℝ) 1,Γ (s,0)=0
  γ1:∀s∈Icc (0:ℝ) 1,Γ (s,1)=criticalOrbit d (cc s) p
  γconst:∀t∈Icc (0:ℝ) 1,Γ (1,t)=0
  left:∀s t z,J ((s,t),Θ ((s,t),z))=z
  right:∀s t z,Θ ((s,t),J ((s,t),z))=z
  base:∀z,Θ ((1,0),z)=z
  zero:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,Θ ((s,t),(0:ℂ))=Γ (s,t)
  marks:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,∀i:ℕ,0 < i → i < p → 
    Θ ((s,t),criticalOrbit d a i)=criticalOrbit d (cc s) i

namespace Motion
variable {d p:ℕ}{a c:ℂ}(M:Motion d p a c)
theorem inj(s t:ℝ):Injective (fun z=>M.Θ ((s,t),z)):=fun z w he=>by
  change M.Θ ((s,t),z)=M.Θ ((s,t),w) at he
  exact (M.left s t z).symm.trans ((congrArg (fun u=>M.J ((s,t),u)) he).trans (M.left s t w))
theorem inv_base(z:ℂ):M.J ((1,0),z)=z:=by exact (congrArg (fun u=>M.J ((1,0),u)) (M.base z).symm).trans (M.left 1 0 z)

theorem avoid {s t:ℝ}(hs:s∈Icc (0:ℝ) 1)(ht:t∈Icc (0:ℝ) 1){z:ℂ}(hz:z∈oldMarks d p a)(hp:0<p):
    M.Θ ((s,t),z)≠M.Γ (s,t)∧∀i:ℕ,0 < i → i < p → M.Θ ((s,t),z)≠criticalOrbit d (M.cc s) i:=by
  refine ⟨?_,?_⟩
  · intro he
    have h: M.Θ ((s,t),z)=M.Θ ((s,t),0):=he.trans (M.zero s hs t ht).symm
    exact hz 0 hp (by simpa using M.inj s t h)
  · intro i hi hip h
    apply hz i hip
    exact M.inj s t (h.trans (M.marks s hs t ht i hi hip).symm)
theorem inv_avoid {s t:ℝ}(hs:s∈Icc (0:ℝ) 1)(ht:t∈Icc (0:ℝ) 1){z:ℂ}
    (h0:z≠M.Γ (s,t))(h1:∀i:ℕ,0 < i → i < p → z≠criticalOrbit d (M.cc s) i):
    M.J ((s,t),z)∈oldMarks d p a:=by
  intro i hip he
  have h:z=M.Θ ((s,t),criticalOrbit d a i):=by rw[←he,M.right]
  by_cases hi:i=0
  · subst i
    exact h0 (h.trans (by simpa using M.zero s hs t ht))
  · exact h1 i (Nat.pos_of_ne_zero hi) hip (h.trans (M.marks s hs t ht i (Nat.pos_of_ne_zero hi) hip))

theorem at_zero_map(hp:0<p):MapsTo (fun z=>M.Θ ((0,0),z)) (oldMarks d p a) (oldMarks d p c):=by
  intro z hz i hi
  obtain ⟨h0,h1⟩:=M.avoid (s:=0) (t:=0) (by simp) (by simp) hz hp
  by_cases he:i=0
  · subst i
    rw[M.γ0 0 (by simp)] at h0
    simpa using h0
  · have h:=h1 i (Nat.pos_of_ne_zero he) hi
    rwa[M.cc0] at h

theorem constant_top_avoid(hp:0<p)(ha:criticalOrbit d a p=0)
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1){z:ℂ}(hz:z∈oldMarks d p a):
    M.Θ ((1,t),z)∈newMarks d p a:=by
  intro i hi hip
  obtain ⟨h0,h1⟩:=M.avoid (s:=1) (t:=t) (by simp) ht hz hp
  by_cases he:i=p
  · subst i
    rw[M.γconst t ht] at h0
    rwa[ha]
  · have h:=h1 i hi (lt_of_le_of_ne hip he)
    rwa[M.cc1] at h

theorem moving_top_avoid(hp:0<p){s:ℝ}(hs:s∈Icc (0:ℝ) 1){z:ℂ}(hz:z∈oldMarks d p a):
    M.Θ ((s,1),z)∈newMarks d p (M.cc s):=by
  intro i hi hip
  obtain ⟨h0,h1⟩:=M.avoid (s:=s) (t:=1) hs (by simp) hz hp
  by_cases he:i=p
  · subst i;rwa[M.γ1 s hs] at h0
  · exact h1 i hi (lt_of_le_of_ne hip he)

end Motion

theorem actual_linked_root_chain {d p:ℕ}(hd:0<d)(hp:0<p){a c:ℂ}
    (ha:criticalOrbit d a p=0)(M:Motion d p a c){X:Set ℂ}
    (hΩ:(criticalIter d a)⁻¹'X⊆X)(hXT:X⊆oldMarks d p a)
    {π σ:ℂ→ℂ}
    (hπ:Htp X (oldMarks d p a) id π)
    (hσ:Htp (oldMarks d p c) (oldMarks d p c) id σ)
    (hG4:Htp (oldMarks d p c) (newMarks d p c)
      (fun z=>M.Θ ((0,1),M.J ((0,0),z))) σ):
    ∃r:ℂ→ℂ,ContinuousOn r ((criticalIter d a)⁻¹'X)∧
      (∀z∈(criticalIter d a)⁻¹'X,criticalIter d c (r z)=σ (M.Θ ((0,0),π (criticalIter d a z))))∧
      DeckMap d ((criticalIter d a)⁻¹'X) r∧
      Htp ((criticalIter d a)⁻¹'X) (oldMarks d p c) r (fun z=>σ (M.Θ ((0,0),π z))):=by
  let P:=criticalIter d a
  let Ω:=P⁻¹'X
  let TD:=oldMarks d p a
  let TC:=oldMarks d p c
  have hP:MapsTo P Ω X:=fun _ hz=>hz
  have hRot:∀z∈Ω,∀ζ:ℂ,ζ^d=1→ζ*z∈Ω:=by
    intro z hz ζ hζ
    change criticalIter d a (ζ*z)∈X
    rw[criticalIter_rotation d a z ζ hζ];exact hz
  have hOldNew:TD⊆newMarks d p a:=by
    intro z hz i hi hip
    by_cases he:i=p
    · subst i;rw[ha];simpa using hz 0 hp
    · exact hz i (lt_of_le_of_ne hip he)
  have hπCopy:=hπ
  obtain ⟨V₁,hV₁,hV₁0,hV₁1,hV₁M⟩:=hπCopy
  have hA1:∀t∈Icc (0:ℝ) 1,∀w∈X,∀i:ℕ,0 < i → i ≤ p → V₁ (t,w)≠criticalOrbit d a i:=
    fun t ht w hw=>hOldNew (hV₁M ⟨ht,hw⟩)
  obtain ⟨r₁,hr₁,he₁,hD₁,ht₁⟩:=actual_marked_root_stage hd hp (T:=TD) hP hRot
    (cc:=fun _=>a) continuousOn_const hV₁ hA1
    (J:=fun q=>q.2) continuousOn_snd (fun _ _ _ h=>h)
    continuousOn_id (fun w hw=>(hV₁0 (P w) hw).symm)
    (fun _ _ _ _=>rfl)
  have hπc:ContinuousOn π X:=htp_cont_right hπ
  have hπm:MapsTo π X TD:=htp_map_right hπ
  let V₂:ℝ × ℂ→ℂ:=fun q=>M.Θ ((1,q.1),π q.2)
  have hV₂:ContinuousOn V₂ (Icc (0:ℝ) 1×ˢX):=
    M.ΘCont.comp_continuousOn ((by fun_prop : ContinuousOn (fun q:ℝ × ℂ=>((1:ℝ),q.1)) _).prodMk
      (hπc.comp continuousOn_snd (fun _ hq=>hq.2)))
  obtain ⟨r₂,hr₂,he₂,hD₂,ht₂⟩:=actual_marked_root_stage hd hp (T:=TD) hP hRot
    (cc:=fun _=>a) continuousOn_const hV₂
    (fun t ht w hw=>M.constant_top_avoid hp ha ht (hπm hw))
    (J:=fun q=>q.2) continuousOn_snd (fun _ _ _ h=>h)
    hr₁ (fun z hz=>by change criticalIter d a (r₁ z)=M.Θ ((1,0),π (P z));rw[M.base,he₁ z hz,hV₁1 _ hz]) hD₁
  let V₃:ℝ × ℂ→ℂ:=fun q=>M.Θ ((1-q.1,1),π q.2)
  let J₃:ℝ × ℂ→ℂ:=fun q=>M.J ((1-q.1,0),q.2)
  have hSub(t:ℝ)(ht:t∈Icc (0:ℝ) 1):1-t∈Icc (0:ℝ) 1:=⟨by linarith[ht.2],by linarith[ht.1]⟩
  have hV₃:ContinuousOn V₃ (Icc (0:ℝ) 1×ˢX):=
    M.ΘCont.comp_continuousOn ((by fun_prop : ContinuousOn (fun q:ℝ × ℂ=>(1-q.1,(1:ℝ))) _).prodMk
      (hπc.comp continuousOn_snd (fun _ hq=>hq.2)))
  have hJ₃:Continuous J₃:=M.JCont.comp (by fun_prop)
  obtain ⟨r₃,hr₃,he₃,hD₃,ht₃⟩:=actual_marked_root_stage hd hp (T:=TD) hP hRot
    (cc:=fun t=>M.cc (1-t)) (M.ccCont.comp (by fun_prop)).continuousOn hV₃
    (fun t ht w hw=>M.moving_top_avoid hp (hSub t ht) (hπm hw)) hJ₃.continuousOn
    (fun t ht w hw=>M.inv_avoid (hSub t ht) (by simp)
      (by rw[M.γ0 _ (hSub t ht)];simpa using hw 0 hp) (fun i _ hi=>hw i hi))
    hr₂ (fun z hz=>by simpa[V₃,V₂,M.cc1] using he₂ z hz) hD₂
  let θ:ℂ→ℂ:=fun z=>M.Θ ((0,0),z)
  let θ':ℂ→ℂ:=fun z=>M.J ((0,0),z)
  have hθ:Continuous θ:=M.ΘCont.comp (by fun_prop)
  have hθ':Continuous θ':=M.JCont.comp (by fun_prop)
  have hθM:MapsTo θ TD TC:=M.at_zero_map hp
  have hθ'M:MapsTo θ' TC TD:=by
    intro z hz
    exact M.inv_avoid (s:=0) (t:=0) (by simp) (by simp)
      (by rw[M.γ0 _ (by simp)];simpa[M.cc0] using hz 0 hp)
      (fun i _ hi=>by simpa[M.cc0] using hz i hi)
  obtain ⟨V₄,hV₄,hV₄0,hV₄1,hV₄M⟩:=hG4
  let W₄:ℝ × ℂ→ℂ:=fun q=>V₄ (q.1,θ (π q.2))
  have hW₄:ContinuousOn W₄ (Icc (0:ℝ) 1×ˢX):=
    hV₄.comp ((continuousOn_fst).prodMk (hθ.comp_continuousOn (hπc.comp continuousOn_snd (fun _ hq=>hq.2))))
      (fun q hq=>⟨hq.1,hθM (hπm hq.2)⟩)
  obtain ⟨r,hr,he,hD,ht₄⟩:=actual_marked_root_stage hd hp (T:=TD) hP hRot
    (cc:=fun _=>c) continuousOn_const hW₄
    (fun t ht w hw=>hV₄M ⟨ht,hθM (hπm hw)⟩)
    (J:=fun q=>θ' q.2) (hθ'.comp continuous_snd).continuousOn
    (fun t ht w hw=>hθ'M hw) hr₃
    (fun z hz=>by change criticalIter d c (r₃ z)=V₄ (0,θ (π (P z)))
                  rw[hV₄0 _ (hθM (hπm hz))]
                  have hh:=he₃ z hz
                  have hEq:θ' (θ (π (P z)))=π (P z):=M.left 0 0 _
                  change criticalIter d c (r₃ z)=M.Θ ((0,1),θ' (θ (π (P z))))
                  rw[hEq]
                  simpa[V₃,M.cc0] using hh)
    hD₃
  have ht₁':Htp Ω TD id r₁:=ht₁
  have ht₂':Htp Ω TD r₁ r₂:=ht₂
  have ht₃':Htp Ω TD r₂ (θ'∘r₃):=by
    apply htp_congr ht₃
    · intro z hz;simpa[J₃] using (M.inv_base (r₂ z)).symm
    · intro z hz;simp[J₃,θ']
  have ht₄':Htp Ω TD (θ'∘r₃) (θ'∘r):=ht₄
  have hh:=htp_trans (htp_trans (htp_trans ht₁' ht₂') ht₃') ht₄'
  have hLeft:Htp Ω TC θ r:=htp_congr (htp_comp_left hh hθ.continuousOn hθM)
    (fun _ _=>rfl) (fun z _=>(M.right 0 0 (r z)).symm)
  have hRight0:=htp_comp_left (htp_mono hπ hΩ subset_rfl) hθ.continuousOn hθM
  have hRight1:=htp_comp_right hσ (hθ.comp_continuousOn (hπc.mono hΩ))
    (fun z hz=>hθM (hπm (hΩ hz)))
  have hRight:=htp_trans hRight0 hRight1
  refine ⟨r,hr,?_,hD,htp_trans (htp_symm hLeft) hRight⟩
  intro z hz
  have h:=he z hz
  change criticalIter d c (r z)=V₄ (1,θ (π (P z))) at h
  rwa[hV₄1 _ (hθM (hπm hz))] at h

end GeneralMultibrot.ActualPrimitiveLinkedRootChain
