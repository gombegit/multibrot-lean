/- Genuine degree-general Side.ω and Side.step are constructed
recursively from the actual complete metric data. Use the
already proved physical radial push theorem; the same τ is
kept literally, and its Bp bound is not transferred. -/
module
public import GeneralMultibrot.ActualB13CoarseMetricsFromPhysicalData
public import GeneralMultibrot.ActualB14SideMetricPathAvoidance
public import GeneralMultibrot.ActualB13PhysicalOmegaStep
public import GeneralMultibrot.ActualB14SideNestedPhysicalRegion
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 7500000
variable {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l b:ℕ}{r Λ R C δ:ℝ}
    (B:ActualSideCombinatorics p l b δ)(S:ActualSideMetrics hd c p l r Λ R C δ)

include B in
theorem actual_side_high_outside_charts (hr:1<r)(hΛ:r≤Λ):
    ∀j i,i<p (l*j)→∀z,δ≤greenPotential d c z → r≤‖S.χ j i z‖:=by
  intro j
  induction j with
  | zero=>
    intro i hi z hz
    have hi0:i<p 0:=by simpa only[Nat.mul_zero] using hi
    exact le_of_not_gt (fun H=>(S.root i hi0 z H).not_ge hz)
  | succ j ih=>
    intro i hi z hz
    by_contra! h
    have hn:=S.nest j i hi z h
    have hP:=ih (i%p (l*j)) (Nat.mod_lt _ (side_period_pos B _)) z hz
    have h1:1≤Λ:=hr.le.trans hΛ
    have h2:‖S.χ j (i%p (l*j)) z‖≤Λ*‖S.χ j (i%p (l*j)) z‖:=
      le_mul_of_one_le_left (norm_nonneg _) h1
    have hInv:1/r<1:=(div_lt_one (zero_lt_one.trans hr)).2 hr
    exact (hInv.trans hr).not_ge (hP.trans (h2.trans hn))

def actualSideRecursiveOmega (Ω:ℕ→ℝ→ℂ):(j:ℕ)→ℕ→ℝ→ℂ
  | 0,k=>join (actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^k*δ) ((d:ℝ)^(k%p 0)*δ)) (Ω (k%p 0))
  | j+1,k=>chartPush (S.χ (j+1) (k%p (l*(j+1))))∘
    join (actualSideHigh hd c δ p l j k)
      (join (actualSideRecursiveOmega Ω j (actualSideParent p l j k))
        (join (physicalChartRadial (S.χ j (k%p (l*j))) Λ) (S.τ j k)))

include B in
theorem actual_side_recursive_omega_fields
    (hc:c∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)(Ω:ℕ→ℝ→ℂ)
    (hΩ:∀i<p 0,FullPath ({z:ℂ|∀v<p 0,1≤‖S.χ 0 v z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ i) ((S.χ 0 i).symm 1) (Ω i)):
    let ω:=actualSideRecursiveOmega S Ω
    (∀j k,k<p (l*j+1)→FullPath ({z|1≤‖S.χ j (k%p (l*j)) z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ k) ((S.χ j (k%p (l*j))).symm 1) (ω j k))∧
    (∀j k,k<p (l*(j+1)+1)→Lnd (positivePostcritical d c)ᶜ (ω (j+1) k)
      (join (actualSideHigh hd c δ p l j k)
        (join (ω j (actualSideParent p l j k))
          (join (physicalChartRadial (S.χ j (k%p (l*j))) Λ) (S.τ j k)))))∧
    (∀k<p (l*0+1),∀i<p 0,∀t∈I₁,1≤‖S.χ 0 i (ω 0 k t)‖)∧
    ∀k<p (l*0+1),Lnd (positivePostcritical d c)ᶜ (ω 0 k)
      (join (actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^k*δ) ((d:ℝ)^(k%p 0)*δ)) (Ω (k%p 0))):=by
  intro ω
  have hHeight(k:ℕ):δ≤(d:ℝ)^k*δ:=by
    have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    simpa only[one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) B.δpos.le
  have hFar:=actual_side_high_outside_charts B S hr hΛ
  have hInitial(k:ℕ):FullPath ({z:ℂ|∀v<p 0,1≤‖S.χ 0 v z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ k) ((S.χ 0 (k%p 0)).symm 1) (ω 0 k):=by
    let i:=k%p 0
    have hi:i<p 0:=Nat.mod_lt _ B.root
    have H:=actual_high_join_path hd hc B.δpos (hHeight k) (hHeight i)
      (s:=((d:ℝ)^k*δ,0)) (e:=((d:ℝ)^i*δ,0))
    have h:=H.mono (V := {z:ℂ|∀v<p 0,1≤‖S.χ 0 v z‖}∩(positivePostcritical d c)ᶜ) (fun z hz=>⟨fun v hv=>hr.le.trans (hFar 0 v (by simpa only[Nat.mul_zero] using hv) z hz.1),hz.2⟩)
    simpa only[ω,actualSideRecursiveOmega,actualSideStart,physicalHighJoin,actualDirectHighAccessBridge,i]
      using! h.cat (hΩ i hi)
  have hInd(j:ℕ)(k:ℕ)(hk:k<p (l*(j+1)+1))
      (hOld:FullPath ({z|1≤‖S.χ j (actualSideParent p l j k%p (l*j)) z‖}∩(positivePostcritical d c)ᶜ)
        (actualSideStart hd c δ (actualSideParent p l j k))
        ((S.χ j (actualSideParent p l j k%p (l*j))).symm 1)
        (ω j (actualSideParent p l j k))):
      FullPath ({z|1≤‖S.χ (j+1) (k%p (l*(j+1))) z‖}∩(positivePostcritical d c)ᶜ)
        (actualSideStart hd c δ k) ((S.χ (j+1) (k%p (l*(j+1)))).symm 1) (ω (j+1) k)∧
      Lnd (positivePostcritical d c)ᶜ (ω (j+1) k)
        (join (actualSideHigh hd c δ p l j k)
          (join (ω j (actualSideParent p l j k))
            (join (physicalChartRadial (S.χ j (k%p (l*j))) Λ) (S.τ j k)))):=by
    let par:Fin (p (l*(j+1)))→Fin (p (l*j)):=fun i=>⟨i.val%p (l*j),Nat.mod_lt _ (side_period_pos B _)⟩
    let i:Fin (p (l*(j+1))):=⟨k%p (l*(j+1)),Nat.mod_lt _ (side_period_pos B _)⟩
    have hPer:p (l*j)∣p (l*(j+1)):=
      actual_side_period_divides B (Nat.mul_le_mul_left l (Nat.le_succ j))
    have hPar:(par i).val=k%p (l*j):=Nat.mod_mod_of_dvd k hPer
    have hP:=B.parent j k hk
    rw[hP.2] at hOld
    have H:=actual_physical_omega_step hd hc
      (fun v:Fin (p (l*j))=>S.χ j v.val) (fun v:Fin (p (l*(j+1)))=>S.χ (j+1) v.val) par
      hr hΛ B.δpos
      (fun v w hne=>S.sib j v.val v.isLt w.val w.isLt (fun h=>hne (Fin.ext h)))
      (fun v w hne=>S.sib (j+1) v.val v.isLt w.val w.isLt (fun h=>hne (Fin.ext h)))
      (fun v z hz=>S.nest j v.val v.isLt z hz)
      (actual_side_positive_census B S j) (actual_side_positive_census B S (j+1))
      (fun z hz v=>hr.le.trans (hFar (j+1) v.val v.isLt z hz))
      i (s:=((d:ℝ)^k*δ,0)) (e:=((d:ℝ)^(actualSideParent p l j k)*δ,0))
      (hHeight k) (hHeight (actualSideParent p l j k))
      (ω:=ω j (actualSideParent p l j k)) (τ:=S.τ j k)
      (by simpa only[hPar,actualSideStart] using hOld)
      (by
        have T:=S.τ_pth j k hk
        refine ⟨T.1,?_,?_,T.2.2.2⟩
        · intro z hz
          have H:=T.2.1 hz
          refine ⟨by simpa only[hPar] using H.1,?_⟩
          intro v hv
          exact H.2 v.val v.isLt (by simpa only[hPar] using congrArg Fin.val hv)
        · simpa only[hPar,Complex.ofReal_div,Complex.ofReal_one] using T.2.2.1)
    simpa only[ω,actualSideRecursiveOmega,actualSideHigh,actualSideStart,physicalHighJoin,
      actualDirectHighAccessBridge,hPar,Complex.ofReal_div,Complex.ofReal_one,i] using! H
  have hPath:∀j k,k<p (l*j+1)→FullPath ({z|1≤‖S.χ j (k%p (l*j)) z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ k) ((S.χ j (k%p (l*j))).symm 1) (ω j k):=by
    intro j
    induction j with
    | zero=>
      intro k hk
      have H:=(hInitial k).mono (V := {z:ℂ|1≤‖S.χ 0 (k%p 0) z‖}∩(positivePostcritical d c)ᶜ) (fun z hz=>⟨hz.1 (k%p 0) (Nat.mod_lt _ B.root),hz.2⟩)
      simpa only[Nat.mul_zero] using H
    | succ j ih=>intro k hk;exact (hInd j k hk (ih _ (B.parent j k hk).1)).1
  refine ⟨hPath,fun j k hk=>(hInd j k hk (hPath j _ (B.parent j k hk).1)).2,?_,?_⟩
  · intro k hk i hi t ht
    exact ((hInitial k).2.1 ht).1 i hi
  · intro k hk
    exact ((hInitial k).mono inter_subset_right).refl_class

end GeneralMultibrot.ActualB14PieceQc
