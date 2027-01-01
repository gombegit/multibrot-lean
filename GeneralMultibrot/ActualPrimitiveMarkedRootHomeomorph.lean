/- Actual degree-d homeomorphic lift from a noncritical complement
homeomorphism and its literal calibrated root. All d roots, not
just the quadratic ± pair. Reconstructed source draft; no fresh
kernel validation yet. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedRootStage
public import GeneralMultibrot.TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveMarkedRootStage
namespace GeneralMultibrot.ActualPrimitiveMarkedRootHomeomorph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3400000

theorem actual_marked_root_homeomorph {d:ℕ}(hd:0<d){a c:ℂ}{U V:Set ℂ}
    (hU:IsOpen U)(hV:IsOpen V)(ha:a∉U)(hc:c∉V)
    (H:↥U≃ₜ↥V){h g:ℂ→ℂ}(hMark:∀(z:ℂ)(hz:z∈U),h z=(H ⟨z,hz⟩:ℂ))
    (hg:ContinuousOn g ((criticalIter d a)⁻¹'U))
    (hEq:∀z∈(criticalIter d a)⁻¹'U,criticalIter d c (g z)=h (criticalIter d a z))
    (hDeck:DeckMap d ((criticalIter d a)⁻¹'U) g):
    ∃G:↥((criticalIter d a)⁻¹'U)≃ₜ↥((criticalIter d c)⁻¹'V),∀z,(G z:ℂ)=g z:=by
  let P:=criticalIter d a
  let Q:=criticalIter d c
  let A:=P⁻¹'U
  let B:=Q⁻¹'V
  have hP:Continuous P:=by unfold P criticalIter;fun_prop
  have hQ:Continuous Q:=by unfold Q criticalIter;fun_prop
  have hAo:IsOpen A:=hU.preimage hP
  have hBo:IsOpen B:=hV.preimage hQ
  have hEqP (z:ℂ)(hz:z∈A):Q (g z)=h (P z):=hEq z hz
  have hMap:MapsTo g A B:=by
    intro z hz
    change Q (g z)∈V
    rw[hEqP _ hz,hMark _ hz]
    exact (H ⟨P z,hz⟩).2
  have hNZ:∀z∈A,z≠0:=by
    intro z hz he
    apply ha
    change criticalIter d a z∈U at hz
    rw[he,criticalIter_zero hd] at hz
    exact hz
  have hNR:∀z∈A,g z≠0:=by
    intro z hz he
    apply hc
    have hh:=hMap hz
    change criticalIter d c (g z)∈V at hh
    rwa[he,criticalIter_zero hd] at hh
  have hI:InjOn g A:=by
    intro z hz w hw he
    have hP':P z=P w:=by
      have h' := congrArg Q he
      rw[hEqP _ hz,hEqP _ hw,hMark _ hz,hMark _ hw] at h'
      exact congrArg (fun v:↥U=>(v:ℂ)) (H.injective (Subtype.ext h'))
    obtain ⟨ζ,⟨hζ,hz'⟩,_⟩:=(criticalIter_eq_iff_rotation (hNZ w hw)).1 hP'
    have he':g w=ζ*g w:=he.symm.trans (by rw[hz',hDeck w hw ζ hζ])
    have hζ1:ζ=1:=mul_right_cancel₀ (hNR w hw) (by simpa using he'.symm)
    simpa[hζ1] using hz'
  have hSur:SurjOn g A B:=by
    intro w hw
    let v:=H.symm ⟨Q w,hw⟩
    obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq ((v:ℂ)-a) hd
    have hPu:P u=v:=by unfold P criticalIter;rw[hu];ring
    have huA:u∈A:=by change P u∈U;rw[hPu];exact v.2
    have hQu:Q (g u)=Q w:=by
      rw[hEqP _ huA,hMark _ huA]
      have he:(⟨P u,huA⟩:↥U)=v:=Subtype.ext hPu
      rw[he,show H v=⟨Q w,hw⟩ from H.apply_symm_apply _]
    obtain ⟨ζ,⟨hζ,hw'⟩,_⟩:=(criticalIter_eq_iff_rotation (hNR u huA)).1 hQu.symm
    refine ⟨ζ*u,?_,?_⟩
    · change P (ζ*u)∈U
      change criticalIter d a (ζ*u)∈U
      rw[criticalIter_rotation d a u ζ hζ];exact huA
    · rw[hDeck u huA ζ hζ]
      exact hw'.symm
  let f:A→B:=fun z=>⟨g z,hMap z.2⟩
  have hf:Continuous f:=(continuousOn_iff_continuous_restrict.1 hg).subtype_mk _
  have hfi:Injective f:=fun x y h=>Subtype.ext (hI x.2 y.2 (congrArg Subtype.val h))
  have hfs:Surjective f:=by
    intro y
    obtain ⟨x,hx,he⟩:=hSur y.2
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hfo:IsOpenMap f:=by
    intro S hS
    obtain ⟨C,hC,hEqC⟩:=isOpen_induced_iff.1 hS
    have hOpen:IsOpen (C∩A):=hC.inter hAo
    have hIm:IsOpen (g ''(C∩A)):=
      hOpen.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ) (hg.mono inter_subset_right) (hI.mono inter_subset_right) rfl
    have hEq':f ''S=Subtype.val⁻¹'(g ''(C∩A)):=by
      ext y;constructor
      · rintro ⟨z,hz,rfl⟩
        rw[←hEqC] at hz
        exact ⟨z,⟨hz,z.2⟩,rfl⟩
      · rintro ⟨z,hz,he⟩
        exact ⟨⟨z,hz.2⟩,by rw[←hEqC];exact hz.1,Subtype.ext he⟩
    rw[hEq'];exact hIm.preimage continuous_subtype_val
  exact ⟨(Equiv.ofBijective f ⟨hfi,hfs⟩).toHomeomorphOfContinuousOpen hf hfo,fun _=>rfl⟩

end GeneralMultibrot.ActualPrimitiveMarkedRootHomeomorph
