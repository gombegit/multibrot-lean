/- Extraction of the true two-parameter configuration from one
genuine linked path component of the marked critical path space.
No assumed continuation of arbitrary marked parameters. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedPaths
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
namespace GeneralMultibrot.ActualPrimitiveLinkedConfigurationSquare
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
local notation "I" => unitInterval

theorem actual_linked_configuration_square {d p:ℕ}{a c:ℂ}{V:Set ℂ}
    (hL:Linked d p c V a)(E:ℂ≃ₜ↥V)
    (hAvoid:∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉V)
    (γ₀:C(I,ℂ))(hγ:(c,γ₀)∈MarkedPaths d p)(hγV:range γ₀⊆V):
    ∃(cc:I→ℂ)(Γ:I×I→ℂ),Continuous cc∧Continuous Γ∧
      cc 0=c∧cc 1=a∧(∀s,Config d p (cc s))∧
      (∀s,Γ (s,0)=0)∧(∀s,Γ (s,1)=criticalOrbit d (cc s) p)∧
      (∀s t,∀i:Fin p,0 < i.val → Γ (s,t)≠criticalOrbit d (cc s) i.val)∧
      (∀t,Γ (0,t)=γ₀ t)∧(∀t,Γ (1,t)=0):=by
  obtain ⟨γ,hγ',hJ⟩:=hL
  have hPath:(c,γ)∈MarkedPaths d p:=hJ.target_mem
  have hJoin:=actual_disk_paths_joined E hAvoid hPath hγ hγ' hγV
  obtain ⟨g,hg⟩:=(hJ.trans hJoin).symm
  let cc:I→ℂ:=fun s=>(g s).1
  let Γ:I×I→ℂ:=fun q=>(g q.1).2 q.2
  have hcc:Continuous cc:=continuous_fst.comp g.continuous
  have hΓ:Continuous Γ:=by
    exact continuous_eval.comp ((continuous_snd.comp (g.continuous.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨cc,Γ,hcc,hΓ,congrArg Prod.fst g.source,congrArg Prod.fst g.target,
    fun s=>(hg s).1,fun s=>(hg s).2.1,fun s=>(hg s).2.2.1,fun s t i hi=>(hg s).2.2.2 t i hi,?_,?_⟩
  · intro t
    change (g 0).2 t=γ₀ t
    rw[g.source]
  · intro t
    change (g 1).2 t=0
    rw[g.target]
    rfl
end GeneralMultibrot.ActualPrimitiveLinkedConfigurationSquare
