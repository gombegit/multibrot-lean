/-  The w comparison needs no original-registry rank table at
positive coarse levels: literal physical τ sharing plus the Side
step and divisibility give exact common low-path cancellation.
The root uses its actual shared native ray on the outer collar. -/
module
public import GeneralMultibrot.ActualB13SideLiteralResidueMetric
public import GeneralMultibrot.ActualB13SharedLowRouteWClass
public import GeneralMultibrot.ActualB14SidePcExComparisonInputs
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4200000

variable {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l bound:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l bound δ)
    (S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)

def ActualRootSharedLow {c:ℂ}(U:ActualGeneralSide hd c p l r Λ R C δ):Prop:=
  ∃L:ℕ→ℝ→ℂ,(∀i<p 0,FullPath (positivePostcritical d c)ᶜ
    (actualSideStart hd c δ i) ((U.χ 0 i).symm 1) (L i))∧
    ∀k<p (l*0+1),Lnd (positivePostcritical d c)ᶜ (U.ω 0 k)
      (join (actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^k*δ) ((d:ℝ)^(k%p 0)*δ)) (L (k%p 0)))

include B hd
lemma actual_side_start_height_ge (k:ℕ):δ≤(d:ℝ)^k*δ:=by
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  simpa only[one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) B.δpos.le

/-- The low path is chosen literally by the physical child and
not by the final rotated native access. -/
theorem actual_side_step_common_low {c:ℂ}(U:ActualGeneralSide hd c p l r Λ R C δ)
    (hr:1<r)(hΛ:r≤Λ)(hShare:ActualSharedTau U)(j k k':ℕ)
    (hk:k<p (l*(j+1)+1))(hk':k'<p (l*(j+1)+1))(hSame:k%p (l*(j+1))=k'%p (l*(j+1))):
    let e:=actualSideParent p l j k
    let h:=k%p (l*j)
    let low:=join (U.ω j e) (join (physicalChartRadial (U.χ j h) Λ) (U.τ j k))
    FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ e)
      ((U.χ (j+1) (k%p (l*(j+1)))).symm 1) low∧
    Lnd (positivePostcritical d c)ᶜ (U.ω (j+1) k) (join (actualSideHigh hd c δ p l j k) low)∧
    Lnd (positivePostcritical d c)ᶜ (U.ω (j+1) k')
      (join (actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^k'*δ) ((d:ℝ)^e*δ)) low):=by
  intro e h low
  have hMul:l*j+1≤l*(j+1):=by rw[Nat.mul_succ];have hstride:=B.stride;omega
  have hD:p (l*j+1)∣p (l*(j+1)):=actual_side_period_divides B hMul
  have hD':p (l*j)∣p (l*(j+1)):=actual_side_period_divides B (Nat.mul_le_mul_left l (Nat.le_succ j))
  have hE:actualSideParent p l j k'=e:=by
    change k'%p (l*j+1)=k%p (l*j+1)
    rw[←Nat.mod_mod_of_dvd k' hD,←Nat.mod_mod_of_dvd k hD,hSame]
  have hh:k'%p (l*j)=h:=by
    change k'%p (l*j)=k%p (l*j)
    rw[←Nat.mod_mod_of_dvd k' hD',←Nat.mod_mod_of_dvd k hD',hSame]
  have hτ:U.τ j k'=U.τ j k:=by rw[hShare j k' hk',hShare j k hk,hSame]
  have hPar:=B.parent j k hk
  have hhi:h<p (l*j):=Nat.mod_lt _ (side_period_pos B _)
  have hω:=actual_side_omega_positive_full U hPar.1
  change FullPath _ (actualSideStart hd c δ e) ((U.χ j (e%p (l*j))).symm 1) _ at hω
  rw[hPar.2] at hω
  have hrPath:=actual_side_parent_radial_safe B U.toActualSideMetrics hr hΛ j h hhi
  have htPath:=actual_side_tau_safe B U.toActualSideMetrics hr hΛ j k hk
  refine ⟨hω.cat (hrPath.cat htPath),U.step j k hk,?_⟩
  have he:=U.step j k' hk'
  rw[hh,hτ] at he
  simpa only[actualSideHigh,hE,low] using he

theorem actual_side_w_cmp_from_shared_tau
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)
    (hSA:ActualSharedTau S)(hSB:ActualSharedTau T)
    (hRA:ActualRootSharedLow S)(hRB:ActualRootSharedLow T)
    (F:ℂ≃ₜℂ)(J:ℕ)(hMark:∀k<p (l*J+1),F (actualSideMark d a k)=actualSideMark d b k)
    (hExt:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)):
    ∀j≤J,∀k<p (l*j+1),∀k'<p (l*j+1),k%p (l*j)=k'%p (l*j)→
      Lnd (finitePostcritical d b (p (l*J+1)))ᶜ (F∘S.w j k k') (T.w j k k'):=by
  intro j hj k hk k' hk' hSame
  let N:=p (l*J+1)
  have hMap:=actual_F_maps_finite_prefix_compl (N:=N) F hMark
  have haSub:(positivePostcritical d a)ᶜ⊆(finitePostcritical d a N)ᶜ:=compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have hbSub:(positivePostcritical d b)ᶜ⊆(finitePostcritical d b N)ᶜ:=compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have hWa:=S.loop j k hk k' hk' hSame
  have hWb:=T.loop j k hk k' hk' hSame
  have hShared:
      ∃wa wb:ℝ→ℂ,Lnd (positivePostcritical d a)ᶜ (join (S.ω j k) (reversePath (S.ω j k'))) wa∧
        Lnd (positivePostcritical d b)ᶜ (join (T.ω j k) (reversePath (T.ω j k'))) wb∧
        Lnd (finitePostcritical d b N)ᶜ (F∘wa) wb:=by
    cases j with
    | zero=>
      obtain ⟨L,hL,hω⟩:=hRA
      obtain ⟨L',hL',hω'⟩:=hRB
      let i:=k%p 0
      have hi:i<p 0:=Nat.mod_lt _ B.root
      have hSame':k'%p 0=i:=by simpa only[Nat.mul_zero,i] using hSame.symm
      let s:ℝ×ℝ:=((d:ℝ)^k*δ,0)
      let s':ℝ×ℝ:=((d:ℝ)^k'*δ,0)
      let base:ℝ×ℝ:=((d:ℝ)^i*δ,0)
      have hωk:=hω k hk
      have hωk':=hω k' hk'
      have hωb:=hω' k hk
      have hωb':=hω' k' hk'
      rw[hSame'] at hωk' hωb'
      exact ⟨_,_,actual_exterior_shared_low_w_transport hd ha hb B.δpos s s' base
        (actual_side_start_height_ge (hd:=hd) B k) (actual_side_start_height_ge (hd:=hd) B k')
        (actual_side_start_height_ge (hd:=hd) B i) F hMap hExt
        (hL i hi) (hL' i hi) hωk hωk' hωb hωb'⟩
    | succ j=>
      obtain ⟨L,hA,hA'⟩:=actual_side_step_common_low B S hr hΛ hSA j k k' hk hk' hSame
      obtain ⟨L',hB,hB'⟩:=actual_side_step_common_low B T hr hΛ hSB j k k' hk hk' hSame
      let s:ℝ×ℝ:=((d:ℝ)^k*δ,0)
      let s':ℝ×ℝ:=((d:ℝ)^k'*δ,0)
      let base:ℝ×ℝ:=((d:ℝ)^(actualSideParent p l j k)*δ,0)
      exact ⟨_,_,actual_exterior_shared_low_w_transport hd ha hb B.δpos s s' base
        (actual_side_start_height_ge (hd:=hd) B k) (actual_side_start_height_ge (hd:=hd) B k')
        (actual_side_start_height_ge (hd:=hd) B _) F hMap hExt L L' hA hA' hB hB'⟩
  obtain ⟨wa,wb,hA,hB,hC⟩:=hShared
  have hWAC:Lnd (finitePostcritical d b N)ᶜ (F∘S.w j k k') (F∘wa):=
    (((hWa.symm.trans hA).mono haSub).comp F.continuous hMap)
  exact hWAC.trans (hC.trans ((hB.symm.trans hWb).mono hbSub))


/-- Exact conversion of the one finite marked comparison produced
by the original rank registry: no separate w calibration premise
is needed. The remaining input comprises only true E and Eaux
classes under that same F at every shallow own finite prefix. -/
theorem actual_general_cmp_from_single_marked_registry
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)
    (hSA:ActualSharedTau S)(hSB:ActualSharedTau T)
    (hRA:ActualRootSharedLow S)(hRB:ActualRootSharedLow T)
    (hRegistry:∀J:ℕ,∃F:ℂ≃ₜℂ,ActualSideQC F∧
      (∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))∧
      (∀k<p (l*J+1),F (actualSideMark d a k)=actualSideMark d b k)∧
      ∀j≤J,∀k<p (l*j+1),
        Lnd (finitePostcritical d b (p (l*j+1)))ᶜ (F∘S.E j k) (T.E j k)∧
        Lnd (finitePostcritical d b (p (l*j+1)))ᶜ (F∘S.Eaux j k) (T.Eaux j k)):
    ActualGeneralCmp S T:=by
  intro J
  obtain ⟨F,hF,hExt,hMark,hCmp⟩:=hRegistry J
  refine ⟨F,hF,hExt,hMark,?_⟩
  intro j hj k hk
  exact ⟨(hCmp j hj k hk).1,(hCmp j hj k hk).2,
    actual_side_w_cmp_from_shared_tau B S T ha hb hr hΛ hSA hSB hRA hRB F J hMark hExt j hj k hk⟩

end GeneralMultibrot.ActualB14PieceQc
