/- True forward transport of every deeper marked actual polynomial-like
return under a global physical hybrid-coordinate homeomorphism.
Arbitrarily small child collars and finite intermediate orbit
control are proved before transporting domains, so the proper
component and the filled set are literal, not guessed by tuning. -/
module
public import GeneralMultibrot.ActualGRLocalControlledReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRLocalControlledReturn
namespace GeneralMultibrot.ActualGRForwardNestedReturn
set_option maxHeartbeats 2000000

/-- A fully actual child return of period n*m becomes a genuine
model return of period m, with exactly the J-image filled set. -/
theorem actual_forward_nested_little_return {d n m:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)
    {c a:ℂ}(P:MarkedReturnData d n c)(C:MarkedReturnData d (n*m) c)
    (hSub:littleFill C.L⊆littleFill P.L)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z)):
    ∃ R:MarkedReturnData d m a,littleFill R.L=J '' littleFill C.L:=by
  let F:=((criticalIter d c)^[n])
  let f:=criticalIter d a
  let O:Set ℂ:=⋂ j∈Finset.range (m+1), (F^[j])⁻¹' P.L.U
  have hO:IsOpen O:=isOpen_biInter_finset (fun j _=>P.L.Uopen.preimage ((return_continuous d c n).iterate j))
  have hPO:littleFill C.L⊆O:=by
    intro z hz
    refine mem_iInter₂.2 (fun j _=>?_ )
    exact littleFill_subset_U P.L ((show MapsTo F (littleFill P.L) (littleFill P.L) from
      fun _ h=>littleFill_return_invariant P.L h).iterate j (hSub hz))
  obtain ⟨C',hFill,hVC,hVO⟩:=actual_little_return_shrink_into_open hd (Nat.mul_pos hn hm) C hO hPO
  let U:Set ℂ:=J '' C'.L.U
  let V:Set ℂ:=J '' C'.L.V
  have hUo:IsOpen U:=J.isOpenMap _ C'.L.Uopen
  have hVo:IsOpen V:=J.isOpenMap _ C'.L.Vopen
  have hUc:IsPreconnected U:=
    (C'.component ▸ isPreconnected_connectedComponentIn).image J J.continuous.continuousOn
  have hCl:closure U=J '' closure C'.L.U:=by
    exact (J.image_closure C'.L.U).symm
  have hUcomp:IsCompact (closure U):=hCl.symm ▸ C'.L.compactClosure.image J.continuous
  have hUV:closure U⊆V:=by rw [hCl];exact image_mono C'.L.closureIn
  have h0U:(0:ℂ)∈U:=⟨0,littleFill_subset_U C'.L C'.zero,hJ0⟩
  have hConjIter(z:ℂ)(hz:z∈closure C'.L.V)(j:ℕ)(hj:j≤m):f^[j] (J z)=J (F^[j] z):=by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih (by omega)]
      rw [hConj _ ((mem_iInter₂.1 (hVO hz)) j (Finset.mem_range.2 (by omega)))]
  have hConjM:∀z∈closure C'.L.V,f^[m] (J z)=J ((criticalIter d c)^[n*m] z):=by
    intro z hz
    rw [hConjIter z hz m le_rfl,show F^[m]=((criticalIter d c)^[n*m]) from (Function.iterate_mul _ _ _).symm]
  have hMap:MapsTo (f^[m]) U V:=by
    rintro _ ⟨z,hz,rfl⟩
    rw [hConjM z (subset_closure (C'.L.closureIn (subset_closure hz)))]
    exact mem_image_of_mem J (C'.L.maps hz)
  have hFr : ∀ z∈frontier U, f^[m] z∉V:=by
    intro w hw
    rw [←J.image_frontier] at hw
    obtain ⟨z,hz,rfl⟩:=hw
    rw [hConjM z (subset_closure (C'.L.closureIn hz.1))]
    rintro ⟨p,hp,he⟩
    exact C'.L.frontierAvoid z hz (J.injective he ▸ hp)
  have hUeq:U=connectedComponentIn ((f^[m])⁻¹' V) 0:=by
    refine subset_antisymm (hUc.subset_connectedComponentIn h0U hMap) ?_
    apply isPreconnected_connectedComponentIn.subset_of_disjoint_frontier
    · refine disjoint_left.2 ?_
      intro z hz hz'
      exact hFr z hz' (show z∈(f^[m])⁻¹' V from connectedComponentIn_subset ((f^[m])⁻¹' V) 0 hz)
    · exact ⟨0,mem_connectedComponentIn (hMap h0U),h0U⟩
  have hSkip:∀z∈U,∀j:ℕ,0<j→j<m→f^[j] z≠0:=by
    rintro z ⟨w,hw,rfl⟩ j hj hjm he
    rw [hConjIter w (subset_closure (C'.L.closureIn (subset_closure hw))) j hjm.le,←hJ0] at he
    have h:=J.injective he
    rw [show F^[j]=(criticalIter d c)^[n*j] from (Function.iterate_mul _ _ _).symm] at h
    exact C'.skip w hw (n*j) (Nat.mul_pos hn hj) (Nat.mul_lt_mul_of_pos_left hjm hn) h
  have hCrit:∀ z∈U,z≠0→deriv (f^[m]) z≠0:=by
    intro z hz hz0 he
    change deriv ((criticalIter d a)^[m]) z=0 at he
    rw [deriv_iterate_eq_cycleMultiplier] at he
    obtain ⟨j,hj,hj0⟩:=(cycleMultiplier_eq_zero_iff hd a z m).1 he
    by_cases j0:j=0
    · subst j;exact hz0 (by simpa[orbitPoint] using hj0)
    · exact hSkip z hz j (Nat.pos_of_ne_zero j0) hj hj0
  let R:LittleReturn d a m:=⟨U,V,hUo,hVo,hUcomp,hUV,hMap,hFr,hCrit⟩
  have hVcon:IsPreconnected V:=C'.connected.image J J.continuous.continuousOn
  have hVbd:Bornology.IsBounded V:=(hVC.image J.continuous).isBounded.subset (image_mono subset_closure)
  have hVfull:IsPreconnected Vᶜ:=by
    rw [show Vᶜ=J '' C'.L.Vᶜ from (J.image_compl C'.L.V).symm]
    exact C'.full.image J J.continuous.continuousOn
  have hK:littleFill R=J '' littleFill C'.L:=by
    ext z
    constructor
    · intro hz
      have hz0:z∈U:=littleFill_subset_U R hz
      obtain ⟨w,hw,rfl⟩:=hz0
      have hEvery:∀j:ℕ,((criticalIter d c)^[n*m])^[j] w∈C'.L.U ∧
        (f^[m])^[j] (J w)=J (((criticalIter d c)^[n*m])^[j] w):=by
        intro j
        induction j with
        | zero => exact ⟨hw,rfl⟩
        | succ j ih =>
          have he : (f^[m])^[j+1] (J w)=J (((criticalIter d c)^[n*m])^[j+1] w):=by
            rw [iterate_succ_apply',iterate_succ_apply',ih.2,hConjM _
              (subset_closure (C'.L.closureIn (subset_closure ih.1)))]
          obtain ⟨w',hw',he'⟩:=hz (j+1)
          exact ⟨J.injective (he'.trans he) ▸ hw',he⟩
      exact ⟨w,fun j=>(hEvery j).1,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      have he:∀j:ℕ,(f^[m])^[j] (J w)=J (((criticalIter d c)^[n*m])^[j] w):=by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [iterate_succ_apply',iterate_succ_apply',ih,hConjM _
            (subset_closure (C'.L.closureIn (subset_closure (hw j))))]
      intro j
      rw [he j]
      exact mem_image_of_mem J (hw j)
  have h0R:(0:ℂ)∈littleFill R:=by rw [hK,←hJ0];exact mem_image_of_mem J C'.zero
  let R':MarkedReturnData d m a:=⟨R,hUeq,hVcon,hVbd,hVfull,hSkip,h0R⟩
  exact ⟨R',hK.trans (congrArg (fun K:Set ℂ=>J '' K) hFill)⟩
end GeneralMultibrot.ActualGRForwardNestedReturn
