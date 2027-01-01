/- Closure persistence of the literal marked path class inside an
admissible source family. No path connectivity of the parameter
family, no MLC, no claims about arbitrary exterior points. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
open GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
namespace GeneralMultibrot.ActualPrimitiveLinkedClosureContinuation
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_linked_locus_isClopen {d p:ℕ}{T:Set ℂ}
    (E:↥T→Set ℂ)(hGraph:IsOpen (setOf (fun q : ↥T × ℂ => q.2 ∈ E q.1)))
    (hOpen:∀x,IsOpen (E x))(hPath:∀x,IsPathConnected (E x))
    (hChart:∀x,Nonempty (ℂ≃ₜ↥(E x)))
    (hZero:∀x,(0:ℂ)∈E x)(hEnd:∀x,criticalOrbit d x p∈E x)
    (hAvoid:∀(x:↥T)(i:Fin p),Nat.lt 0 i.val →criticalOrbit d x i.val∉E x)
    (hCfg:∀x:↥T,Config d p x)
    (a:ℂ):
    IsClopen {x : ↥T | Linked d p x (E x) a}:=by
  let Good:Set (↥T):={x | Linked d p x (E x) a}
  have hLocal(x:↥T):∀ᶠ y in 𝓝 x,(x∈Good↔y∈Good):=by
    obtain ⟨δ,hδ⟩:=(hPath x).joinedIn 0 (hZero x) (criticalOrbit d x p) (hEnd x)
    let γ:C(unitInterval,ℂ):=⟨δ,δ.continuous⟩
    have hγE:range γ⊆E x:=by rintro _ ⟨u,rfl⟩;exact hδ u
    have hγ:(x.val,γ)∈MarkedPaths d p:=by
      refine ⟨hCfg x,δ.source,δ.target,?_⟩
      intro u i hi he
      exact hAvoid x i hi (he ▸ hγE (mem_range_self u))
    obtain ⟨r,hr,hMark⟩:=moved_marked_near hγ
    let O:Set (↥T × unitInterval):={q | moved d p x γ (q.1,q.2)∈E q.1}
    have hOo:IsOpen O:=by
      change IsOpen ((fun q : ↥T × unitInterval => (q.1,moved d p x γ (q.1,q.2))) ⁻¹' (setOf (fun q : ↥T × ℂ => q.2 ∈ E q.1)))
      apply hGraph.preimage
      exact continuous_fst.prodMk ((moved d p x γ).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    have hSub:({x}:Set (↥T))×ˢ(univ:Set unitInterval)⊆O:=by
      rintro ⟨y,u⟩ ⟨hy,hu⟩
      have h:y=x:=mem_singleton_iff.1 hy
      subst y
      change moved d p x γ (x,u)∈E x
      simpa[moved] using hγE (mem_range_self u)
    obtain ⟨V,W,hVo,hWo,hxV,hAll,hVW⟩:=generalized_tube_lemma
      (isCompact_singleton (x:=x)) ((isCompact_univ : IsCompact (univ:Set unitInterval))) hOo hSub
    filter_upwards [hVo.mem_nhds (hxV rfl),continuous_subtype_val.continuousAt.eventually
      (ball_mem_nhds x.val hr)] with y hy hBall
    let γy: C(unitInterval,ℂ):=(moved d p x γ).curry y
    have hγy:((y:ℂ),γy)∈MarkedPaths d p:=hMark y hBall
    have hγyE:range γy⊆E y:=by
      rintro _ ⟨u,rfl⟩
      exact hVW (show (y,u) ∈ V ×ˢ W from ⟨hy,hAll (mem_univ u)⟩)
    have hJoin:JoinedIn (MarkedPaths d p) (x.val,γ) (y.val,γy):=
      moved_joined_on_ball hr hMark hBall
    constructor
    · rintro ⟨γx,hγxE,hγx⟩
      obtain ⟨Jx⟩:=hChart x
      have hComp:=actual_disk_paths_joined Jx (hAvoid x) hγx.target_mem hγ hγxE hγE
      exact ⟨γy,hγyE,hγx.trans (hComp.trans hJoin)⟩
    · rintro ⟨γ',hγ'E,hγ'⟩
      obtain ⟨Jy⟩:=hChart y
      have hComp:=actual_disk_paths_joined Jy (hAvoid y) hγ'.target_mem hγy hγ'E hγyE
      exact ⟨γ,hγE,hγ'.trans (hComp.trans hJoin.symm)⟩
  have hGo:IsOpen Good:=isOpen_iff_mem_nhds.2 fun x hx=>
    (hLocal x).mono fun y hy=>hy.mp hx
  have hGc:IsClosed Good:=isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx=>
    (hLocal x).mono fun y hy h=>hx (hy.mpr h))
  exact ⟨hGc,hGo⟩

/-- Near-class closure stability uses the SAME center on every sample
in the specified relatively open linked locus. No uniqueness of a
center in a global polynomial sublevel is needed. -/
theorem actual_linked_of_closure_open_disk_family {d p:ℕ}{T:Set ℂ}
    (E:↥T→Set ℂ)(hGraph:IsOpen (setOf (fun q : ↥T × ℂ => q.2 ∈ E q.1)))
    (hOpen:∀x,IsOpen (E x))(hPath:∀x,IsPathConnected (E x))
    (hChart:∀x,Nonempty (ℂ≃ₜ↥(E x)))
    (hZero:∀x,(0:ℂ)∈E x)(hEnd:∀x,criticalOrbit d x p∈E x)
    (hAvoid:∀(x:↥T)(i:Fin p),Nat.lt 0 i.val →criticalOrbit d x i.val∉E x)
    (hCfg:∀x:↥T,Config d p x)
    (a:ℂ)(OO:Set (↥T))
    (hOO:∀x∈OO,Linked d p x (E x) a)
    (x:↥T)(hx:x∈closure OO): Linked d p x (E x) a:=by
  have hC:=actual_linked_locus_isClopen E hGraph hOpen hPath hChart hZero hEnd hAvoid hCfg a
  have hSub : OO ⊆ {y : ↥T | Linked d p y (E y) a} := fun y hy => hOO y hy
  exact (closure_minimal hSub hC.1) hx

end GeneralMultibrot.ActualPrimitiveLinkedClosureContinuation
