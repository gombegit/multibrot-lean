/- Source-only actual core linkage using LOCAL disk neighborhoods
only. No continuous global selection of varying return domains,
no path-connected parameter copy, and no root-isolation axiom.
Local compact-core room remains a physical input to obtain from
the moving primitive copy geometry. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
namespace GeneralMultibrot.ActualPrimitiveLocallyChartedCoreLink
set_option maxHeartbeats 3000000

/-- A same-center linked path in one actual disk containing the
connected central core can be moved into EVERY open neighborhood
of that core, with its true endpoints and relative marked class
unchanged. This needs only connectedness of the core, not local
connectedness or simply connectedness of the core itself. -/
theorem actual_core_link_every_neighborhood {d p:ℕ}{a c:ℂ}{K E:Set ℂ}
    (hK:IsPreconnected K)(h0:0∈K)(hEnd:criticalOrbit d c p∈K)
    (hKE:K⊆E)(hE:IsOpen E)(J:ℂ≃ₜ↥E)
    (hAvoid:∀i:Fin p,Nat.lt 0 i.val →criticalOrbit d c i.val∉E)
    (hLink:Linked d p c E a):
    ∀V:Set ℂ,IsOpen V→K⊆V→Linked d p c V a:=by
  intro V hV hKV
  let U:=connectedComponentIn (E∩V) 0
  have hUo:IsOpen U:=(hE.inter hV).connectedComponentIn
  have hKU:K⊆U:=hK.subset_connectedComponentIn h0 (subset_inter hKE hKV)
  have hUcon:IsConnected U:=⟨⟨0,hKU h0⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨η,hη⟩:=(hUo.isConnected_iff_isPathConnected.1 hUcon).joinedIn
    0 (hKU h0) (criticalOrbit d c p) (hKU hEnd)
  let γ':C(unitInterval,ℂ):=⟨η,η.continuous⟩
  have hγU:range γ'⊆U:=by rintro _ ⟨t,rfl⟩;exact hη t
  have hγE:range γ'⊆E:=hγU.trans ((connectedComponentIn_subset _ _).trans inter_subset_left)
  have hγV:range γ'⊆V:=hγU.trans ((connectedComponentIn_subset _ _).trans inter_subset_right)
  obtain ⟨γ,hγE',hJ⟩:=hLink
  have hγMem:(c,γ')∈MarkedPaths d p:=by
    refine ⟨hJ.target_mem.1,η.source,η.target,?_⟩
    intro t i hi he
    exact hAvoid i hi (he ▸ hγE (mem_range_self t))
  exact ⟨γ',hγV,hJ.trans (actual_disk_paths_joined J hAvoid hJ.target_mem hγMem hγE' hγE)⟩

/-- Same-center linkage throughout an actual PRECONNECTED set of
parameters, using one suitable local disk around each compact
core. The parameter set can be quite non-path-connected. The
local room condition is the true moving core inclusion and
marked-point avoidance, not a desired link or an assumed global
continuous family of target disks. -/
theorem actual_locally_charted_core_linked_from_center
    {d p:ℕ}{T:Set ℂ}(hT:IsPreconnected T)
    (K:T→Set ℂ)(hK:∀x,IsPreconnected (K x))
    (h0:∀x,(0:ℂ)∈K x)(hEnd:∀x,criticalOrbit d x p∈K x)
    (hCfg:∀x : T,Config d p x)
    (hLocal:∀x:T,∃E:Set ℂ,IsOpen E∧IsPathConnected E∧Nonempty (ℂ≃ₜ↥E)∧
      ∀ᶠ y in 𝓝 x,K y⊆E∧∀i:Fin p,Nat.lt 0 i.val →criticalOrbit d y i.val∉E)
    (a:T)(ha:criticalOrbit d a p=0):
    ∀x:T,∀V:Set ℂ,IsOpen V→K x⊆V→Linked d p x V a:=by
  let Good:Set T:={x|∀V:Set ℂ,IsOpen V→K x⊆V→Linked d p x V a}
  have hLoc(x:T):∀ᶠ y in 𝓝 x,x∈Good↔y∈Good:=by
    obtain ⟨E,hE,hPath,⟨J⟩,hRoom⟩:=hLocal x
    have hx:=hRoom.self_of_nhds
    obtain ⟨η,hη⟩:=hPath.joinedIn 0 (hx.1 (h0 x)) (criticalOrbit d x p) (hx.1 (hEnd x))
    let γ:C(unitInterval,ℂ):=⟨η,η.continuous⟩
    have hγE:range γ⊆E:=by rintro _ ⟨t,rfl⟩;exact hη t
    have hγ:(x.val,γ)∈MarkedPaths d p:=by
      refine ⟨hCfg x,η.source,η.target,?_⟩
      intro t i hi he
      exact hx.2 i hi (he ▸ hγE (mem_range_self t))
    obtain ⟨r,hr,hMark⟩:=moved_marked_near hγ
    let O:Set (T×unitInterval):={q|moved d p x γ (q.1,q.2)∈E}
    have hOo:IsOpen O:=hE.preimage ((moved d p x γ).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    have hSub:({x}:Set T)×ˢ(univ:Set unitInterval)⊆O:=by
      rintro ⟨y,t⟩ ⟨hy,ht⟩
      have he:y=x:=mem_singleton_iff.1 hy
      subst y
      change moved d p x γ (x,t)∈E
      simpa[moved] using hγE (mem_range_self t)
    obtain ⟨V,W,hVo,hWo,hxV,hAll,hVW⟩:=generalized_tube_lemma
      (isCompact_singleton (x:=x)) ((isCompact_univ : IsCompact (univ:Set unitInterval))) hOo hSub
    filter_upwards[hRoom,hVo.mem_nhds (hxV rfl),
      continuous_subtype_val.continuousAt.eventually (ball_mem_nhds x.val hr)] with y hyRoom hy hball
    let γy:C(unitInterval,ℂ):=(moved d p x γ).curry y
    have hγy:(y.val,γy)∈MarkedPaths d p:=hMark _ hball
    have hγyE:range γy⊆E:=by rintro _ ⟨t,rfl⟩;exact hVW (show (y,t) ∈ V ×ˢ W from ⟨hy,hAll (mem_univ t)⟩)
    have hJoin:JoinedIn (MarkedPaths d p) (x.val,γ) (y.val,γy):=
      moved_joined_on_ball hr hMark hball
    constructor
    · intro hxGood
      obtain ⟨lam,hLamE,hLam⟩:=hxGood E hE hx.1
      have hComp:=actual_disk_paths_joined J hx.2 hLam.target_mem hγ hLamE hγE
      have hLink:Linked d p y E a:=⟨γy,hγyE,hLam.trans (hComp.trans hJoin)⟩
      exact actual_core_link_every_neighborhood (hK y) (h0 y) (hEnd y) hyRoom.1 hE J hyRoom.2 hLink
    · intro hyGood
      obtain ⟨lam,hLamE,hLam⟩:=hyGood E hE hyRoom.1
      have hComp:=actual_disk_paths_joined J hyRoom.2 hLam.target_mem hγy hLamE hγyE
      have hLink:Linked d p x E a:=⟨γ,hγE,hLam.trans (hComp.trans hJoin.symm)⟩
      exact actual_core_link_every_neighborhood (hK x) (h0 x) (hEnd x) hx.1 hE J hx.2 hLink
  have hGo:IsOpen Good:=isOpen_iff_mem_nhds.2 fun x hx=>(hLoc x).mono fun y hy=>hy.mp hx
  have hGc:IsClosed Good:=isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2
    fun x hx=>(hLoc x).mono fun y hy h=>hx (hy.mpr h))
  have haGood:a∈Good:=by
    intro V hV hKV
    obtain ⟨E,_,_,_,hRoom⟩:=hLocal a
    have hA:=hRoom.self_of_nhds
    let γ:C(unitInterval,ℂ):=ContinuousMap.const unitInterval 0
    have hγ:(a.val,γ)∈MarkedPaths d p:=by
      refine ⟨hCfg a,rfl,ha.symm,?_⟩
      intro t i hi he
      exact hA.2 i hi (he ▸ hA.1 (h0 a))
    refine ⟨γ,?_,JoinedIn.refl hγ⟩
    rintro _ ⟨t,rfl⟩
    exact hKV (h0 a)
  letI:PreconnectedSpace T:=isPreconnected_iff_preconnectedSpace.1 hT
  have hAll:Good=univ:=IsClopen.eq_univ ⟨hGc,hGo⟩ ⟨a,haGood⟩
  intro x
  change x ∈ Good
  rw [hAll]
  exact mem_univ x

end GeneralMultibrot.ActualPrimitiveLocallyChartedCoreLink
