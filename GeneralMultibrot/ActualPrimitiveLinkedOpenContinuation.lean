/- Actual marked-path continuation on a connected parameter family.
The parameter family itself need not be path connected: locally the
paths are moved along a short AMBIENT parameter segment, and the
literal disk fibers keep the same endpoint class. This does not
assume local connectivity of the parameter copy. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedPaths
public import GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
public import Mathlib.Topology.Connected.Clopen
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveLinkedPaths
namespace GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
set_option maxHeartbeats 5500000
set_option autoImplicit false

theorem config_isOpen (d p:ℕ):IsOpen {c:ℂ|Config d p c}:=by
  have hEq:{c:ℂ|Config d p c}=
      (⋂ (i : Fin p),⋂ (j : Fin p),⋂ (hij : i ≠ j),{c:ℂ|criticalOrbit d c i.val≠criticalOrbit d c j.val})∩
      (⋂ (i : Fin p),⋂ (hi : Nat.lt 0 i.val),{c:ℂ|criticalOrbit d c p≠criticalOrbit d c i.val}):=by
    ext c
    simp only [mem_setOf_eq,Config,mem_inter_iff,mem_iInter]
    rfl
  rw[hEq]
  exact (isOpen_iInter_of_finite fun (i : Fin p) => isOpen_iInter_of_finite fun (j : Fin p) =>isOpen_iInter_of_finite fun _=>
    (isClosed_eq (continuous_criticalOrbit d i.val) (continuous_criticalOrbit d j.val)).isOpen_compl).inter
    (isOpen_iInter_of_finite fun (i : Fin p) => isOpen_iInter_of_finite fun _ =>
      (isClosed_eq (continuous_criticalOrbit d p) (continuous_criticalOrbit d i.val)).isOpen_compl)

def moved (d p:ℕ)(x:ℂ)(γ:C(unitInterval,ℂ)):C(ℂ×unitInterval,ℂ):=
  ⟨fun q=>γ q.2+(q.2:ℝ) • (criticalOrbit d q.1 p-criticalOrbit d x p),
    (γ.continuous.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_snd).smul
        (((continuous_criticalOrbit d p).comp continuous_fst).sub continuous_const))⟩

theorem moved_at_self (d p:ℕ)(x:ℂ)(γ:C(unitInterval,ℂ)):
    (moved d p x γ).curry x=γ:=by
  ext u
  simp[moved]

/-- Compactness of the entire marked path gives a SINGLE ambient
parameter radius in which the affine endpoint correction is a
genuine marked path, avoiding all intermediate marks. -/
theorem moved_marked_near {d p:ℕ}{x:ℂ}{γ:C(unitInterval,ℂ)}
    (hγ:(x,γ)∈MarkedPaths d p):
    ∃r>0,∀z∈ball x r,(z,(moved d p x γ).curry z)∈MarkedPaths d p:=by
  let O:Set (ℂ×unitInterval):=⋂ (i : Fin p),⋂ (hi : Nat.lt 0 i.val),
    (setOf (fun q : ℂ × unitInterval => moved d p x γ q ≠ criticalOrbit d q.1 i.val))
  have hOo:IsOpen O:=isOpen_iInter_of_finite fun (i : Fin p) => isOpen_iInter_of_finite fun _ =>
    (isClosed_eq (moved d p x γ).continuous ((continuous_criticalOrbit d i.val).comp continuous_fst)).isOpen_compl
  have hSub:({x}:Set ℂ)×ˢ(univ:Set unitInterval)⊆O:=by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    have he:z=x:=mem_singleton_iff.1 hz
    subst z
    apply mem_iInter.2
    intro i
    apply mem_iInter.2
    intro hi
    change moved d p x γ (x,u) ≠ criticalOrbit d x i.val
    simpa [moved] using hγ.2.2.2 u i hi
  obtain ⟨U,V,hU,hV,hxU,hUV,hProd⟩:=generalized_tube_lemma
    (isCompact_singleton (x:=x)) ((isCompact_univ : IsCompact (univ:Set unitInterval))) hOo hSub
  have hx:x∈U∩{z:ℂ|Config d p z}:=⟨hxU rfl,hγ.1⟩
  obtain ⟨r,hr,hrSub⟩:=Metric.isOpen_iff.1 (hU.inter (config_isOpen d p)) x hx
  refine ⟨r,hr,?_⟩
  intro z hz
  have hU':z∈U:=(hrSub hz).1
  have hCfg:Config d p z:=(hrSub hz).2
  refine ⟨hCfg,?_,?_,?_⟩
  · change γ 0+(0:ℝ) • (criticalOrbit d z p-criticalOrbit d x p)=0
    simp[hγ.2.1]
  · change γ 1+(1:ℝ) • (criticalOrbit d z p-criticalOrbit d x p)=criticalOrbit d z p
    rw[hγ.2.2.1,one_smul]
    abel
  · intro u i hi
    exact mem_iInter.1 (mem_iInter.1 (hProd ⟨hU',hUV (mem_univ u)⟩) i) hi

/-- A sufficiently small ambient complex parameter segment gives
a literal path in MarkedPaths; the interpolation does not require
intermediate parameters to belong to the compact set under study. -/
theorem moved_joined_on_ball {d p:ℕ}{x:ℂ}{γ:C(unitInterval,ℂ)}
    {r:ℝ}(hr:0<r)
    (hMark:∀z∈ball x r,(z,(moved d p x γ).curry z)∈MarkedPaths d p)
    {z:ℂ}(hz:z∈ball x r):
    JoinedIn (MarkedPaths d p) (x,γ) (z,(moved d p x γ).curry z):=by
  let pathParam:unitInterval→ℂ:=fun t=>x+(t:ℝ) • (z-x)
  have hLam:Continuous pathParam:=continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hLamM(t:unitInterval):pathParam t∈ball x r:=by
    rw[mem_ball,dist_eq_norm]
    change ‖x+(t:ℝ) • (z-x)-x‖<r
    rw[add_sub_cancel_left,norm_smul,Real.norm_of_nonneg t.property.1]
    have hzn:‖z-x‖<r:=by simpa only[mem_ball,dist_eq_norm] using hz
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hzn
  let K:unitInterval→ℂ × C(unitInterval,ℂ):=fun t=>(pathParam t,(moved d p x γ).curry (pathParam t))
  have hK:Continuous K:=hLam.prodMk ((moved d p x γ).curry.continuous.comp hLam)
  have hLam0:pathParam 0=x:=by simp[pathParam]
  have hLam1:pathParam 1=z:=by simp[pathParam]
  have h0:K 0=(x,γ):=by
    change (pathParam 0,(moved d p x γ).curry (pathParam 0))=(x,γ)
    rw[hLam0,moved_at_self]
  have h1:K 1=(z,(moved d p x γ).curry z):=by
    change (pathParam 1,(moved d p x γ).curry (pathParam 1))=(z,(moved d p x γ).curry z)
    rw[hLam1]
  exact ⟨⟨⟨K,hK⟩,h0,h1⟩,fun t=>hMark (pathParam t) (hLamM t)⟩

/-- Linked is clopen along an actual connected family of marked
source disks with open incidence graph. The family may cross
outside Multibrot. The domain chart at each parameter is literal,
and ambient local deformation never changes endpoint homotopy
class within that disk. -/
theorem actual_linked_open_disk_family {d p:ℕ}{T:Set ℂ}(hT:IsPreconnected T)
    (E:↥T→Set ℂ)(hGraph:IsOpen (setOf (fun q : ↥T × ℂ => q.2 ∈ E q.1)))
    (hOpen:∀x,IsOpen (E x))(hPath:∀x,IsPathConnected (E x))
    (hChart:∀x,Nonempty (ℂ≃ₜ↥(E x)))
    (hZero:∀x,(0:ℂ)∈E x)(hEnd:∀x,criticalOrbit d x p∈E x)
    (hAvoid:∀(x:↥T)(i:Fin p),Nat.lt 0 i.val →criticalOrbit d x i.val∉E x)
    (hCfg:∀x:↥T,Config d p x)
    {a:ℂ}(x₀:↥T)(hSeed:Linked d p x₀ (E x₀) a):
    ∀x:↥T,Linked d p x (E x) a:=by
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
    let O:Set (↥T×unitInterval):={q | moved d p x γ (q.1,q.2)∈E q.1}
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
  letI:PreconnectedSpace T:=isPreconnected_iff_preconnectedSpace.1 hT
  have hAll:Good=univ:=IsClopen.eq_univ ⟨hGc,hGo⟩ ⟨x₀,hSeed⟩
  intro x
  change x ∈ Good
  rw [hAll]
  exact mem_univ x
end GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
