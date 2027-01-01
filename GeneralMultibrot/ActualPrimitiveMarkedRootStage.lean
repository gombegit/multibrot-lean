/- Degree-neutral marked root-homotopy stage. Adapted from the
mathematical lifting argument of Kaarel Kurik, MLC/Pseudo.lean,
Apache-2.0, pinned 1927e00ddc59. The actual d-fold root homotopy
and uniqueness come from the previously checked PolynomialCovering
theorems. Reconstructed draft; no fresh kernel check yet. -/
module
public import GeneralMultibrot.PolynomialCovering
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualPrimitiveMarkedRootStage
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3700000

def Htp(X Y:Set ℂ)(f g:ℂ→ℂ):Prop:=
  ∃H:ℝ × ℂ→ℂ,ContinuousOn H (Icc 0 1×ˢX)∧
    (∀z∈X,H (0,z)=f z)∧(∀z∈X,H (1,z)=g z)∧MapsTo H (Icc 0 1×ˢX) Y

def DeckMap(d:ℕ)(X:Set ℂ)(g:ℂ→ℂ):Prop:=
  ∀z∈X,∀ζ:ℂ,ζ^d=1→g (ζ*z)=ζ*g z

theorem actual_marked_root_stage {d p:ℕ}(hd:0<d)(hp:0<p){a:ℂ}{Ω X T:Set ℂ}
    (hΩ:MapsTo (criticalIter d a) Ω X)
    (hDeck:∀z∈Ω,∀ζ:ℂ,ζ^d=1→ζ*z∈Ω)
    {cc:ℝ→ℂ}(hcc:ContinuousOn cc (Icc 0 1))
    {v:ℝ × ℂ→ℂ}(hv:ContinuousOn v (Icc 0 1×ˢX))
    (hAvoid:∀t∈Icc (0:ℝ) 1,∀w∈X,∀ i : ℕ, 0 < i → i ≤ p → v (t,w)≠criticalOrbit d (cc t) i)
    {J:ℝ × ℂ→ℂ}(hJ:ContinuousOn J (Icc 0 1×ˢuniv))
    (hJT:∀t∈Icc (0:ℝ) 1,∀z:ℂ,(∀ i < p, z ≠criticalOrbit d (cc t) i)→J (t,z)∈T)
    {r₀:ℂ→ℂ}(hr:ContinuousOn r₀ Ω)
    (hr0:∀z∈Ω,criticalIter d (cc 0) (r₀ z)=v (0,criticalIter d a z))
    (hrDeck:DeckMap d Ω r₀):
    ∃r₁:ℂ→ℂ,ContinuousOn r₁ Ω∧
      (∀z∈Ω,criticalIter d (cc 1) (r₁ z)=v (1,criticalIter d a z))∧DeckMap d Ω r₁∧
      Htp Ω T (fun z=>J (0,r₀ z)) (fun z=>J (1,r₁ z)):=by
  let P:=criticalIter d a
  let g:ℝ × ℂ→ℂ:=fun q=>v (q.1,P q.2)
  let c:ℝ × ℂ→ℂ:=fun q=>cc q.1
  have hP:Continuous P:=by unfold P criticalIter;fun_prop
  have hg:ContinuousOn g (Icc 0 1×ˢΩ):=hv.comp (by fun_prop) (fun q hq=>⟨hq.1,hΩ hq.2⟩)
  have hc:ContinuousOn c (Icc 0 1×ˢΩ):=hcc.comp continuousOn_fst (fun _ hq=>hq.1)
  have hg0:∀q∈Icc 0 1×ˢΩ,g q≠c q:=by
    intro q hq he
    have h:=hAvoid q.1 hq.1 (P q.2) (hΩ hq.2) 1 (by omega) (by omega)
    apply h
    simpa[criticalOrbit_one_of_pos hd,g,c] using he
  obtain ⟨r,hRc,hR,hR0⟩:=lift_moving_parameter hd hc hg hg0 hr hr0
  have hRDeck(z:ℂ)(hz:z∈Ω)(ζ:ℂ)(hζ:ζ^d=1)(t:ℝ)(ht:t∈Icc 0 1):
      r (t,ζ*z)=ζ*r (t,z):=by
    let Q:ℝ × ℂ→ℂ:=fun q=>r (q.1,ζ*q.2)
    let Q':ℝ × ℂ→ℂ:=fun q=>ζ*r q
    have hMap:MapsTo (fun q:ℝ × ℂ=>(q.1,ζ*q.2)) (Icc 0 1×ˢΩ) (Icc 0 1×ˢΩ):=fun q hq=>⟨hq.1,hDeck _ hq.2 ζ hζ⟩
    have hQ:ContinuousOn Q (Icc 0 1×ˢΩ):=hRc.comp (by fun_prop) hMap
    have hQ':ContinuousOn Q' (Icc 0 1×ˢΩ):=continuousOn_const.mul hRc
    have hEQ:∀q∈Icc 0 1×ˢΩ,criticalIter d (c q) (Q q)=g q:=by
      intro q hq
      have h:=hR (q.1,ζ*q.2) (hMap hq)
      change criticalIter d (c q) (Q q)=v (q.1,P (ζ*q.2)) at h
      rwa[show P (ζ*q.2)=P q.2 from criticalIter_rotation d a q.2 ζ hζ] at h
    have hEQ':∀q∈Icc 0 1×ˢΩ,criticalIter d (c q) (Q' q)=g q:=by
      intro q hq;rw[show Q' q=ζ*r q from rfl,criticalIter_rotation d (c q) (r q) ζ hζ];exact hR q hq
    have hStart:∀w∈Ω,Q (0,w)=Q' (0,w):=by
      intro w hw
      change r (0,ζ*w)=ζ*r (0,w)
      rw[hR0 _ (hDeck _ hw ζ hζ),hR0 _ hw,hrDeck w hw ζ hζ]
    exact lift_moving_parameter_unique hd hQ hQ' hEQ hEQ' hg0 hStart (show (t,z)∈Icc 0 1×ˢΩ from ⟨ht,hz⟩)
  have hRavoid:∀q∈Icc 0 1×ˢΩ,∀i<p,r q≠criticalOrbit d (cc q.1) i:=by
    intro q hq i hi he
    have hNo:=hAvoid q.1 hq.1 (P q.2) (hΩ hq.2) (i+1) (by omega) (by omega)
    apply hNo
    have hEq:=hR q hq
    rw[he] at hEq
    change criticalIter d (cc q.1) (criticalOrbit d (cc q.1) i)=v (q.1,P q.2) at hEq
    rw[criticalIter,←criticalOrbit_succ] at hEq
    exact hEq.symm
  refine ⟨fun z=>r (1,z), hRc.comp (by fun_prop) (fun z hz=>⟨by simp,hz⟩),
    (fun z hz=>hR (1,z) ⟨by simp,hz⟩),fun z hz ζ hζ=>hRDeck z hz ζ hζ 1 (by simp),?_⟩
  refine ⟨fun q=>J (q.1,r q),hJ.comp (continuousOn_fst.prodMk hRc) (fun q hq=>⟨hq.1,mem_univ _⟩),
    (fun z hz=>by change J (0,r (0,z))=J (0,r₀ z);rw[hR0 z hz]),(fun _ _=>rfl),?_⟩
  intro q hq
  exact hJT q.1 hq.1 _ (hRavoid q hq)

end GeneralMultibrot.ActualPrimitiveMarkedRootStage
