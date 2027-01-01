/- Actual all-phase touching required by PLY from genuine separated
value-phase LittleReturn. -/
module
public import GeneralMultibrot.ActualRawStripRelativeFiber
public import GeneralMultibrot.ActualFullWakeSeparatedReturn
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualOddPLYTouch
set_option maxHeartbeats 1500000

theorem actual_all_phase_touch_of_value_separation {d n:ℕ}(hd:2≤d)(hn:0<n){c y:ℂ}
    (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i → i < n →(criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)(hy:PeriodicPointOfPeriod d c y n)
    (hRep:1<‖cycleMultiplier d c y n‖)
    (hSep:∀ i : ℕ,0 < i → i < n →
      (criticalIter d c '' littleFill L) ∩ ((criticalIter d c)^[i] '' (criticalIter d c '' littleFill L))⊆{y}):
    ∀ i < n, ∀ j < n, i ≠ j →∀z∈((criticalIter d c)^[i] '' littleFill L)∩((criticalIter d c)^[j] '' littleFill L),
      (criticalIter d c)^[n] z=z∧1<‖deriv ((criticalIter d c)^[n]) z‖:=by
  let f:=criticalIter d c
  let S:=littleFill L
  let K:=f '' S
  have hRet:f^[n] '' S=S:=actual_return_image_little_fill hd L hU hVc hVb h0
  have hRetK:f^[n] '' K=K:=by
    unfold K
    rw [image_image,show (fun x=>f^[n] (f x))=(fun x=>f (f^[n] x)) by
      funext x
      calc f^[n] (f x)=f^[n+1] x:=by rw [iterate_succ_apply]
        _=f (f^[n] x):=by rw [iterate_succ_apply'],←image_image,hRet]
  have hFixK:∀z∈K,f^[n] z∈K:=fun z hz=>hRetK ▸ mem_image_of_mem (f^[n]) hz
  have hTouchK(i j:ℕ)(hi:i<n)(hj:j<n)(hij:i<j) {z:ℂ}
      (hz:z∈(f^[i] '' K)∩(f^[j] '' K)):
      f^[n] z=z ∧ 1<‖deriv (f^[n]) z‖:=by
    obtain ⟨⟨u,hu,huz⟩,⟨v,hv,hvz⟩⟩:=hz
    let a:=n-j+i
    have ha:0<a:=by dsimp [a];omega
    have han:a<n:=by dsimp [a];omega
    have hshift:f^[n-j] z=y:=by
      have hY:f^[n-j] z∈K:=by
        rw [←hvz,←iterate_add_apply,show n-j+j=n by omega]
        exact hFixK v hv
      have hYK:f^[n-j] z∈f^[a] '' K:=by
        refine ⟨u,hu,?_⟩
        rw [←huz,←iterate_add_apply]
      exact mem_singleton_iff.1 (hSep a ha han ⟨hY,hYK⟩)
    have huY:f^[a] u=y:=by rw [show a=n-j+i by rfl,iterate_add_apply,huz,hshift]
    have hInj:InjOn (f^[a]) K:=actual_value_phase_shift_inj hd hn han L hU hVc hVb hVf hSkip h0
    have hUF:f^[n] u=u:=by
      apply hInj (hFixK u hu) hu
      rw [←iterate_add_apply,Nat.add_comm a n,iterate_add_apply,huY]
      exact hy.2
    have hZF:f^[n] z=z:=by rw [←huz,←iterate_add_apply,Nat.add_comm n i,iterate_add_apply,hUF]
    have hP:PeriodicPointOfPeriod d c z n:=⟨hn,hZF⟩
    have hm:cycleMultiplier d c y n=cycleMultiplier d c z n:=by
      rw [←hshift]
      exact cycleMultiplier_periodic_shift hP (n-j)
    rw [deriv_iterate_eq_cycleMultiplier]
    rw [←hm]
    exact ⟨hZF,hRep⟩
  let J:=fun i:ℕ=>if i=0 then n-1 else i-1
  have hJlt:∀i<n,J i<n:=by intro i hi;dsimp[J];split_ifs <;> omega
  have hJeq:∀i<n,f^[i] '' S=f^[J i] '' K:=by
    intro i hi
    by_cases h:i=0
    · subst i
      simp only [J,if_true,iterate_zero,image_id]
      rw [show K=f '' S from rfl,image_image,show (fun x=>f^[n-1] (f x))=f^[n] by funext z;rw [←iterate_succ_apply,show (n-1).succ=n by omega],hRet]
    · simp only [J,if_neg h]
      rw [show K=f '' S from rfl,image_image,show (fun x=>f^[i-1] (f x))=f^[i] by funext z;rw [←iterate_succ_apply,show (i-1).succ=i by omega]]
  intro i hi j hj hij z hz
  have hne:J i≠J j:=by
    dsimp [J]
    split_ifs <;> omega
  have hz':z∈(f^[J i] '' K)∩(f^[J j] '' K):=by rw [←hJeq i hi,←hJeq j hj];exact hz
  rcases lt_or_gt_of_ne hne with h|h
  · exact hTouchK _ _ (hJlt _ hi) (hJlt _ hj) h hz'
  · exact hTouchK _ _ (hJlt _ hj) (hJlt _ hi) h ⟨hz'.2,hz'.1⟩
end GeneralMultibrot.ActualOddPLYTouch
