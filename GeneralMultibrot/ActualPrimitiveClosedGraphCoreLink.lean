/- Source-only from literal compact moving phase-core closed graph
to local Jordan target disks and hence same-center linkage.
This removes global source-chart selection and local
path-connectedness requirements on the actual primitive copy. -/
module
public import GeneralMultibrot.ActualPrimitiveLocallyChartedCoreLink
public import GeneralMultibrot.ActualPrimitiveRoundHost
public import GeneralMultibrot.CanonicalFullContinuumExterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLocallyChartedCoreLink
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitiveRoundHost
namespace GeneralMultibrot.ActualPrimitiveClosedGraphCoreLink
set_option maxHeartbeats 3500000

/-- Closed graph of actual compact cores inside one compact
physical containing set supplies the precise local core inclusion
via the product tube lemma. -/
theorem actual_core_upper_semicontinuity_from_closed_graph
    {X:Type*}[TopologicalSpace X](K:X→Set ℂ){C:Set ℂ}(hC:IsCompact C)
    (hKC:∀x,K x⊆C)(hGraph:IsClosed (setOf (fun q : X × ℂ => q.2 ∈ K q.1)))
    (x:X){O:Set ℂ}(hO:IsOpen O)(hKO:K x⊆O):
    ∀ᶠ y in 𝓝 x,K y⊆O:=by
  let D:=C\O
  have hD:IsCompact D:=hC.diff hO
  let W : Set (Prod X ℂ) := {q | q.2 ∈ K q.1}ᶜ
  have hWo:IsOpen W:=hGraph.isOpen_compl
  have hSub : Set.prod ({x}:Set X) D ⊆ W:=by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    have he:y=x:=mem_singleton_iff.1 hy
    subst y
    exact fun h=>hz.2 (hKO h)
  obtain ⟨U,V,hU,hV,hxU,hDV,hUV⟩:=generalized_tube_lemma
    (isCompact_singleton (x:=x)) hD hWo hSub
  filter_upwards[hU.mem_nhds (hxU (Set.mem_singleton x))] with y hy z hz
  by_contra hn
  exact (hUV (show (y,z) ∈ Set.prod U V from ⟨hy,hDV ⟨hKC y hz,hn⟩⟩)) hz

/-- The actual full central compactum and strict exclusion of all
earlier critical-orbit marks give a genuine Jordan target disk,
with a compact collar still missing those marks. No universal
choice of target disk is needed. -/
theorem actual_mark_avoiding_core_disk {d p:ℕ}{c:ℂ}{K:Set ℂ}
    (hK:IsCompact K)(hConn:IsPreconnected K)(hFull:IsPreconnected Kᶜ)(hNon:K.Nontrivial)
    (hAvoid:∀i:Fin p,Nat.lt 0 i.val →criticalOrbit d c i.val∉K):
    ∃E:Set ℂ,IsOpen E∧IsPathConnected E∧Nonempty (ℂ≃ₜ↥E)∧
      K⊆E∧∀i:Fin p,Nat.lt 0 i.val →criticalOrbit d c i.val∉closure E:=by
  let P:= {i:Fin p//Nat.lt 0 i.val}
  let M:Set ℂ:=range (fun i:P=>criticalOrbit d c i.val.val)
  have hM: M.Finite:=Set.finite_range _
  let V:=Mᶜ
  have hVo:IsOpen V:=hM.isClosed.isOpen_compl
  have hKV:K⊆V:=by
    intro z hz
    rintro ⟨i,rfl⟩
    exact hAvoid i.val i.property hz
  obtain ⟨φ,θ,J⟩:=exterior_pair_exists hK hConn hFull hNon
  obtain ⟨ρ,hρ,hLow⟩:=J.low hVo hKV
  let R:ℝ:=(1+Real.exp ρ)/2
  have hE1:1<Real.exp ρ:=Real.one_lt_exp_iff.2 hρ
  have hR:1<R:=by dsimp[R];linarith
  have hRE:R<Real.exp ρ:=by dsimp[R];linarith
  let E:=roundInside K θ R
  obtain ⟨hDom,hKE,hCl,_⟩:=actual_round_disk_jordan hK hNon.nonempty J hR
  have hEV:closure E⊆V:=by
    rw[hCl]
    intro z hz
    by_cases hk:z∈K
    · exact hKV hk
    · have hzN:‖θ z‖≤R:=by change radius K θ z≤R at hz; rwa[radius,if_neg hk] at hz
      have he:=hLow (θ z) (J.theta_maps hk) (hzN.trans_lt hRE)
      rwa[J.right z hk] at he
  obtain ⟨f,hf,hfd,-⟩:=TauCeti.riemannMapping hDom.isOpen hDom.isSimplyConnected hDom.ne_univ
  let D:ℂ≃ₜ↥E:=Homeomorph.unitBall.trans (hfd.toHomeomorphOfBijOn hDom.isOpen hf).symm
  refine ⟨E,hDom.isOpen,hDom.isOpen.isConnected_iff_isPathConnected.1 hDom.isConnected,⟨D⟩,hKE,?_⟩
  intro i hi hz
  exact (hEV hz) ⟨⟨i,hi⟩,rfl⟩

/-- Defined-period center linkage on the whole ACTUAL connected
copy follows from closed graph and genuine primitive mark
avoidance of its central phase cores. The actual root/phase
boundary cases must still furnish these two concrete geometry
facts; no tuning homeomorphism or MLC is required by this
continuation theorem. -/
theorem actual_closed_graph_primitive_core_link
    {d p:ℕ}{T:Set ℂ}(hT:IsPreconnected T)(K:T→Set ℂ)
    (hK:∀x,IsCompact (K x))(hConn:∀x,IsPreconnected (K x))
    (hFull:∀x,IsPreconnected (K x)ᶜ)(hNon:∀x,(K x).Nontrivial)
    {C:Set ℂ}(hC:IsCompact C)(hKC:∀x,K x⊆C)
    (hGraph:IsClosed (setOf (fun q : T × ℂ => q.2 ∈ K q.1)))
    (h0:∀x,(0:ℂ)∈K x)(hEnd:∀x,criticalOrbit d x p∈K x)
    (hCfg:∀x:T,Config d p x)
    (hAvoid:∀(x:T)(i:Fin p),Nat.lt 0 i.val →criticalOrbit d x i.val∉K x)
    (a:T)(ha:IsCenter d a p):
    ∀x:T,∀V:Set ℂ,IsOpen V→K x⊆V→Linked d p x V a:=by
  apply actual_locally_charted_core_linked_from_center hT K hConn h0 hEnd hCfg ?_ a ha.periodic.2
  intro x
  obtain ⟨E,hE,hPath,hChart,hKE,hAvoidE⟩:=
    actual_mark_avoiding_core_disk (hK x) (hConn x) (hFull x) (hNon x) (hAvoid x)
  have hCore:=actual_core_upper_semicontinuity_from_closed_graph K hC hKC hGraph x hE hKE
  have hMarks:∀ᶠ (y:T) in 𝓝 x,∀i:Fin p,Nat.lt 0 i.val →criticalOrbit d (y:ℂ) i.val∉E:=by
    apply Filter.eventually_all.2
    intro i
    by_cases hi:Nat.lt 0 i.val
    · have hCrt:Continuous (fun y:T=>criticalOrbit d y i.val):=
        (continuous_criticalOrbit d i.val).comp continuous_subtype_val
      have hN:=hCrt.continuousAt.eventually
        (isClosed_closure.isOpen_compl.mem_nhds (hAvoidE i hi))
      exact hN.mono fun (y:T) hy _ hMem=>hy (subset_closure hMem)
    · exact Eventually.of_forall fun _ h=>False.elim (hi h)
  exact ⟨E,hE,hPath,hChart,hCore.and hMarks⟩

end GeneralMultibrot.ActualPrimitiveClosedGraphCoreLink
