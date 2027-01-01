/- True degree-preserving nested collar refinement of the genuine
corrected marked cycle. No tuning, nor arbitrary enlarged degree. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoDiskFibers
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot GeneralMultibrot.PolynomialCovering GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoDiskFibers
namespace GeneralMultibrot.ActualPrimitivePseudoRefinement
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_noncritical_pseudo_component_injective {d:ℕ}(hd:2≤d)(c:ℂ)(φ:ℂ≃ₜℂ)
    {V:Set ℂ}(hVo:IsOpen V)(hV:IsPreconnected V)(hVb:Bornology.IsBounded V)
    (hVf:IsPreconnected Vᶜ)(hc:c∉V){x:ℂ}(hx:(criticalIter d c∘φ) x∈V):
    InjOn (criticalIter d c∘φ) (connectedComponentIn ((criticalIter d c∘φ)⁻¹'V) x):=by
  let F:=criticalIter d c∘φ
  let U:=connectedComponentIn (F⁻¹'V) x
  have hU:U⊆F⁻¹'V:=connectedComponentIn_subset _ _
  intro a ha b hb he
  have hUo:IsOpen U:=(hVo.preimage (actual_pseudo_proper_for_parts hd c φ).continuous).connectedComponentIn
  have hPath:IsPathConnected U:=hUo.isConnected_iff_isPathConnected.mp ⟨⟨a,ha⟩,isPreconnected_connectedComponentIn⟩
  let J:=hPath.joinedIn a ha b hb
  let γ:Path (φ a) (φ b):=J.somePath.map φ.continuous
  have heq:(φ a)^d=(φ b)^d:=by change (φ a)^d+c=(φ b)^d+c at he;exact add_right_cancel he
  apply φ.injective
  exact power_lift_closed_of_full (by omega:0<d) hVb hVf hc γ heq
    (fun t=>show F (J.somePath t)∈V from hU (J.somePath_mem t))

variable {d p:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M M':PseudoMarked d p c φ}
local notation "F" => (criticalIter d c∘φ)
/-- Critical-value membership in the larger iterate preimage forces
membership in the smaller one: its actual orbit lands in the
corresponding smaller marked core, and the larger phases are disjoint. -/
theorem actual_pseudo_critical_mark_refinement (hd:2≤d)(hSub:∀i,M.B i⊆M'.B i)
    (n:ℕ)(i:ZMod p)(hc:c∈M'.pre n i): c∈M.pre n i:=by
  have hC:F 0=c:=by change criticalIter d c (φ 0)=c;rw[M.φ0,criticalIter_zero (by omega)]
  let j:ZMod p:=((n+1:ℕ):ZMod p)
  have hOld:F^[n] c∈M.B j:=by
    have h:=M.core_pre (n+1) 0 M.zero
    change F^[n+1] 0∈M.B (0+((n+1:ℕ):ZMod p)) at h
    rw [iterate_succ_apply,hC,zero_add] at h
    exact h
  have hEq:i=j:=by
    by_contra hne
    exact disjoint_left.1 (M'.Bdisj hne) hc (hSub _ hOld)
  rw [hEq]
  exact hOld

/-- Actual nested-mark inverse component intersection identity. The
one-step induction uses true local criticality and bijectivity; no
assumption about isotopic disks or combinatorial labels. -/
theorem actual_pseudo_refinement_component_intersection (hd:2≤d)
    (hSub:∀i,M.B i⊆M'.B i)(n:ℕ)(i:ZMod p){x:ℂ}(hx:x∈M.pre n i):
    connectedComponentIn (M'.pre n i) x∩M.pre n i=connectedComponentIn (M.pre n i) x:=by
  induction n generalizing x with
  | zero=>
    have h1:connectedComponentIn (M.pre 0 i) x=M.B i:=by
      change connectedComponentIn (M.B i) x=M.B i
      exact (M.Bconn i).connectedComponentIn hx
    have h2:connectedComponentIn (M'.pre 0 i) x=M'.B i:=by
      change connectedComponentIn (M'.B i) x=M'.B i
      exact (M'.Bconn i).connectedComponentIn (hSub i hx)
    rw [h1,h2]
    change M'.B i∩M.B i=M.B i
    exact inter_eq_right.2 (hSub i)
  | succ n ih=>
    let U:=connectedComponentIn (M.pre (n+1) i) x
    let U':=connectedComponentIn (M'.pre (n+1) i) x
    let V:=connectedComponentIn (M.pre n i) (F x)
    let V':=connectedComponentIn (M'.pre n i) (F x)
    have hx':x∈M'.pre (n+1) i:=hSub i hx
    have hxF:F x∈M.pre n i:=by simpa only [PseudoMarked.pre,mem_preimage,iterate_succ_apply] using hx
    have hxF':F x∈M'.pre n i:=hSub i hxF
    have hVV:V'∩M.pre n i=V:=ih hxF
    have hU:U=connectedComponentIn (F ⁻¹' V) x:=M.parent_component hd n i x hx
    have hU':U'=connectedComponentIn (F ⁻¹' V') x:=M'.parent_component hd n i x hx'
    have hVim:F '' U=V:=M.actual_parent_image hd n i x hx
    have hVim':F '' U'=V':=M'.actual_parent_image hd n i x hx'
    have hUsub:U⊆U':=connectedComponentIn_mono _ (fun z hz=>hSub i hz)
    have hcI:c∈V'↔c∈V:=by
      constructor
      · intro hc
        exact hVV ▸ ⟨hc,actual_pseudo_critical_mark_refinement hd hSub n i (connectedComponentIn_subset _ _ hc)⟩
      · intro hc
        exact (hVV.symm ▸ hc).1
    have hVg: V∈M.level n:=⟨i,F x,hxF,rfl⟩
    have hVg': V'∈M'.level n:=⟨i,F x,hxF',rfl⟩
    obtain ⟨hVo,hVb,hVf,hVc⟩:=M.level_geometry hd n ⟨V,hVg⟩
    obtain ⟨hVo',hVb',hVf',hVc'⟩:=M'.level_geometry hd n ⟨V',hVg'⟩
    change U'∩M.pre (n+1) i=U
    refine Subset.antisymm ?_ (fun z hz=>⟨hUsub hz,connectedComponentIn_subset _ _ hz⟩)
    intro y hy
    have hyF':F y∈V':=hVim' ▸ mem_image_of_mem F hy.1
    have hyFpre:F y∈M.pre n i:=by simpa only [PseudoMarked.pre,mem_preimage,iterate_succ_apply] using hy.2
    have hyF:F y∈V:=hVV ▸ ⟨hyF',hyFpre⟩
    by_cases hcv:c∈V
    · have hValues:actualPseudoValues F 1⊆V:=by
        rintro _ ⟨k,hk,rfl⟩
        have hk1:k=1:=by change k∈Icc (1:ℕ) 1 at hk;exact le_antisymm hk.2 hk.1
        subst k
        change F 0∈V
        have he:F 0=c:=by change criticalIter d c (φ 0)=c;rw[M.φ0,criticalIter_zero (by omega)]
        rwa[he]
      have hC0:=actual_pseudo_full_preimage_geometry hd M.φ0 hVo ⟨⟨F x,mem_connectedComponentIn hxF⟩,hVc⟩ hVb hVf 1 hValues
      have hC:IsConnected (F⁻¹'V):=by simpa only[iterate_one] using hC0.2.1
      have hEq:connectedComponentIn (F ⁻¹' V) x=F ⁻¹' V:=hC.isPreconnected.connectedComponentIn (mem_connectedComponentIn hxF)
      rw [hU,hEq]
      exact hyF
    · have hcv':c∉V':=fun hc=>hcv (hcI.1 hc)
      have hBi:=actual_noncritical_pseudo_component_injective hd c φ hVo' hVc' hVb' hVf' hcv' (mem_connectedComponentIn hxF')
      have hyim:F y∈F '' U:=hVim.symm ▸ hyF
      obtain ⟨z,hz,hzy⟩:=hyim
      have hzEq:z=y:=hBi (hU' ▸ hUsub hz) (hU' ▸ hy.1) hzy
      exact hzEq ▸ hz

/-- True fiber degree is preserved under moving both contours to the
larger marked neighborhoods. The common test value is any actual
regular physical point in the smaller target (available in each
nonempty open low collar). -/
theorem actual_pseudo_refinement_degree (hd:2≤d)(hSub:∀i,M.B i⊆M'.B i)
    (n:ℕ)(i:ZMod p){x y:ℂ}(hx:x∈M.pre n i)(hy:y∈M.B i)
    (hReg:y∉actualPseudoValues F n):
    (M.actualTower hd).deg d n ⟨connectedComponentIn (M.pre n i) x,⟨i,x,hx,rfl⟩⟩ =
    (M'.actualTower hd).deg d n ⟨connectedComponentIn (M'.pre n i) x,⟨i,x,hSub i hx,rfl⟩⟩:=by
  rw [←actual_marked_regular_component_fiber M hd n i x hx hy hReg,
      ←actual_marked_regular_component_fiber M' hd n i x (hSub i hx) (hSub i hy) hReg]
  let U:=connectedComponentIn (M.pre n i) x
  let U':=connectedComponentIn (M'.pre n i) x
  have hInt:U'∩M.pre n i=U:=actual_pseudo_refinement_component_intersection hd hSub n i hx
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro z
  change (z∈U∧F^[n] z=y)↔(z∈U'∧F^[n] z=y)
  constructor
  · rintro ⟨hA,hB⟩
    have hA':z∈U'∩M.pre n i:=by rwa [hInt]
    exact ⟨hA'.1,hB⟩
  · rintro ⟨hA,hB⟩
    have hA':z∈U'∩M.pre n i:=⟨hA,(show z∈M.pre n i by change F^[n] z∈M.B i; rwa [hB])⟩
    rw [hInt] at hA'
    exact ⟨hA',hB⟩

end GeneralMultibrot.ActualPrimitivePseudoRefinement
