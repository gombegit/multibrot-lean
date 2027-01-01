/- Genuine labeled critical-orbit path space for all degrees.
Recovered exact geometry of the linked-class definition; no
center uniqueness or persistence assertion is imported as an axiom. -/
module
public import GeneralMultibrot.PolynomialCovering
public import Mathlib.Topology.ContinuousMap.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualPrimitiveLinkedPaths
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

def Config(d p:ℕ)(c:ℂ):Prop:=
  (∀i j:Fin p,i ≠ j → criticalOrbit d c i.val≠criticalOrbit d c j.val)∧
  (∀i:Fin p,0 < i.val → criticalOrbit d c p≠criticalOrbit d c i.val)

def MarkedPaths(d p:ℕ):Set (ℂ × C(unitInterval,ℂ)):=
  {q|Config d p q.1∧q.2 0=0∧q.2 1=criticalOrbit d q.1 p∧
    ∀t:unitInterval,∀i:Fin p,0 < i.val → q.2 t≠criticalOrbit d q.1 i.val}

def Linked(d p:ℕ)(c:ℂ)(V:Set ℂ)(a:ℂ):Prop:=
  ∃γ:C(unitInterval,ℂ),range γ⊆V∧
    JoinedIn (MarkedPaths d p) (a,ContinuousMap.const unitInterval (0:ℂ)) (c,γ)

/-- Two genuine marked paths in the same open disk have a literal
path in the marked path space between them; the homotopy is actual
affine interpolation in disk coordinates. -/
theorem actual_disk_paths_joined {d p:ℕ}{c:ℂ}{V:Set ℂ}
    (E:ℂ≃ₜ↥V)(hAvoid:∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉V)
    {γ γ':C(unitInterval,ℂ)}(hγ:(c,γ)∈MarkedPaths d p)
    (hγ':(c,γ')∈MarkedPaths d p)
    (hV:range γ⊆V)(hV':range γ'⊆V):
    JoinedIn (MarkedPaths d p) (c,γ) (c,γ'):=by
  let A:unitInterval→ℂ:=fun t=>E.symm ⟨γ t,hV (mem_range_self t)⟩
  let B:unitInterval→ℂ:=fun t=>E.symm ⟨γ' t,hV' (mem_range_self t)⟩
  have hA:Continuous A:=E.symm.continuous.comp (γ.continuous.subtype_mk _)
  have hB:Continuous B:=E.symm.continuous.comp (γ'.continuous.subtype_mk _)
  let H:C(unitInterval×unitInterval,ℂ):=⟨fun q=>(E ((1-(q.1:ℝ)) • A q.2+(q.1:ℝ) • B q.2):ℂ),
    continuous_subtype_val.comp (E.continuous.comp (by fun_prop))⟩
  let K:unitInterval→ℂ × C(unitInterval,ℂ):=fun t=>(c,H.curry t)
  have hC:Continuous K:=continuous_const.prodMk H.curry.continuous
  have hAE(t:unitInterval):(E (A t):ℂ)=γ t:=congrArg Subtype.val (E.apply_symm_apply _)
  have hBE(t:unitInterval):(E (B t):ℂ)=γ' t:=congrArg Subtype.val (E.apply_symm_apply _)
  have hEnds₀:A 0=B 0:=by
    apply E.injective
    apply Subtype.ext
    rw[hAE,hBE,hγ.2.1,hγ'.2.1]
  -- Both endpoint values are literal marked points, so the disk
  -- coordinate endpoints coincide before interpolation.
  have hEnds₁:A 1=B 1:=by
    apply E.injective
    apply Subtype.ext
    rw[hAE,hBE,hγ.2.2.1,hγ'.2.2.1]
  have h0:(K 0)=(c,γ):=by
    apply Prod.ext
    · rfl
    · ext t
      simp[K,H,hAE]
  have h1:(K 1)=(c,γ'):=by
    apply Prod.ext
    · rfl
    · ext t
      simp[K,H,hBE]
  refine ⟨⟨⟨K,hC⟩,h0,h1⟩,?_⟩
  intro t
  refine ⟨hγ.1,?_,?_,?_⟩
  · change (E ((1-(t:ℝ)) • A 0+(t:ℝ) • B 0):ℂ)=0
    rw[←hEnds₀,←add_smul,sub_add_cancel,one_smul,hAE,hγ.2.1]
  · change (E ((1-(t:ℝ)) • A 1+(t:ℝ) • B 1):ℂ)=criticalOrbit d c p
    rw[←hEnds₁,←add_smul,sub_add_cancel,one_smul,hAE,hγ.2.2.1]
  · intro u i hi he
    exact hAvoid i hi (he▸(E ((1-(t:ℝ)) • A u+(t:ℝ) • B u)).2)

end GeneralMultibrot.ActualPrimitiveLinkedPaths
