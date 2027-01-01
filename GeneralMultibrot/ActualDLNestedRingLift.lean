/-
DL5 genuine old/new one-hole rings with the SAME physical outer
domain. Their inclusion lifts injectively, with exact +1 real deck
increment. The image is precisely the complement of the actual
added obstacle. Continuous physical annular heights identify
the upper ideal approach without any boundary local connectivity.
-/
module
public import GeneralMultibrot.ActualAnnularHeightCoordinate
public import GeneralMultibrot.CanonicalOuterTurn

@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.CanonicalCoreArea (log_monodromy_of_wind)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnnularHeightCoordinate
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

lemma actual_nested_lift_period_int {h:ℝ}{J:ℂ→ℂ}
    (hp:∀z∈S h,J (z+1)=J z+1):
    ∀z∈S h,∀n:ℤ,J (z+n)=J z+n:=by
  intro z hz n
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    have he:=hp _ (CanonicalIdeal.add_mem hz n)
    push_cast at he ih⊢
    rw [show z+((n:ℂ)+1)=(z+n)+1 by ring,he,ih]
    ring
  | pred n ih=>
    have he:=hp _ (CanonicalIdeal.add_mem hz (-n-1:ℤ))
    push_cast at he ih⊢
    rw [show z+(-(n:ℂ)-1)+1=z+ -(n:ℂ) by ring,ih] at he
    linear_combination -he

/-- Exact inclusion of true nested one-hole complement rings lifts
to a one-sheeted analytic embedded open domain in the old strip. -/
theorem actual_nested_ring_inclusion_lift {U K T:Set ℂ}(hKT:K⊆T)(hKn:K.Nonempty)
    (A:RingCoordinates U K)(B:RingCoordinates U T):
    ∃ J:ℂ→ℂ,DifferentiableOn ℂ J (S B.h)∧MapsTo J (S B.h) (S A.h)∧
      InjOn J (S B.h)∧(∀z∈S B.h,A.P (J z)=B.P z)∧
      (∀z∈S B.h,J (z+1)=J z+1)∧
      J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ:=by
  have hSub:U\T⊆U\K:=fun z hz=>⟨hz.1,fun hk=>hz.2 (hKT hk)⟩
  obtain ⟨a,ha⟩:=hKn
  let b:ℂ:=(B.h/2:ℝ)*Complex.I
  have hb:b∈S B.h:=by simp [b,S,B.chart.af.h_pos]
  obtain ⟨w,hw,he⟩:=A.chart.af.surj _ (hSub (B.chart.af.maps hb))
  obtain ⟨J,Jd,Jm,Je,_⟩:=A.chart.af.lift (S B.h) (isOpen_S _) (convex_S _)
    B.P B.chart.af.diff (fun z hz=>hSub (B.chart.af.maps hz)) b hb w hw he
  have hW: A.P (J b)=A.P (J (b+1)):=by
    rw [Je _ hb,Je _ (by simpa using CanonicalIdeal.add_mem hb 1),B.chart.af.period _ hb]
  obtain ⟨e,he⟩:=A.fibers _ (Jm hb) _ (Jm (by simpa using CanonicalIdeal.add_mem hb 1)) hW
  have Jp:∀z∈S B.h,J (z+1)=J z+e:=A.chart.af.uniq (convex_S _).isPreconnected
    (Jd.continuousOn.comp (by fun_prop) (fun z hz=>by simpa using CanonicalIdeal.add_mem hz 1))
    (Jd.continuousOn.add continuousOn_const)
    (fun z hz=>Jm (by simpa using CanonicalIdeal.add_mem hz 1))
    (fun z hz=>by rw [Je _ (by simpa using CanonicalIdeal.add_mem hz 1),A.chart.af.per (Jm hz) e,Je _ hz,B.chart.af.period _ hz]) hb he
  have windA:wind (fun t:ℝ=>A.P (t+(A.h/2:ℝ)*Complex.I)) a=-1:=by
    obtain ⟨lam,hlam,hLim⟩:=A.exteriorPair.phi_norm
    exact A.chart.physical_winding (fun _ hz=>A.exteriorPair.theta_maps hz.2)
      (fun _ hz=>A.exteriorPair.right _ hz.2) A.exteriorPair.phi_diff
      (fun _ hz he=>A.exteriorPair.phi_maps hz (he ▸ ha)) hlam hLim
      _ (half_pos A.chart.af.h_pos) (half_lt_self A.chart.af.h_pos)
  have windB:wind (fun t:ℝ=>B.P (t+(B.h/2:ℝ)*Complex.I)) a=-1:=by
    obtain ⟨lam,hlam,hLim⟩:=B.exteriorPair.phi_norm
    exact B.chart.physical_winding (fun _ hz=>B.exteriorPair.theta_maps hz.2)
      (fun _ hz=>B.exteriorPair.right _ hz.2) B.exteriorPair.phi_diff
      (fun _ hz he=>B.exteriorPair.phi_maps hz (he ▸ hKT ha)) hlam hLim
      _ (half_pos B.chart.af.h_pos) (half_lt_self B.chart.af.h_pos)
  obtain ⟨l,ld,le,lp⟩:=log_monodromy_of_wind A.chart.af.h_pos A.chart.af.diff A.chart.af.period
    (fun z hz he=>(A.chart.af.maps hz).2 (he ▸ ha))
    (half_pos A.chart.af.h_pos) (half_lt_self A.chart.af.h_pos)
  have lp':∀z∈S A.h,l (z+1)=l z-2*π*Complex.I:=by
    intro z hz
    rw [lp _ hz,windA]
    ring
  have hLine:∀t:ℝ,(t:ℂ)+b∈S B.h:=fun t=>by simpa [S,b] using hb
  have hwind:=wind_eq (J:=fun t:ℝ=>B.P (t+b)) (q:=a) (L:=fun t:ℝ=>l (J (t+b)))
    ((ld.continuousOn.comp Jd.continuousOn Jm).comp (by fun_prop) (fun t _=>hLine t))
    (fun t _=>by rw [le _ (Jm (hLine t)),Je _ (hLine t)])
  have hwind':wind (fun t:ℝ=>B.P (t+b)) a = -1:=windB
  rw [hwind'] at hwind
  have hEq:l (J (b+1))=l (J b)-(e:ℂ)*(2*π*Complex.I):=by
    rw [Jp _ hb,log_period_int lp' (Jm hb)]
  have hs0:((0:ℝ):ℂ)+b=b:=by simp
  have hs1:((1:ℝ):ℂ)+b=b+1:=by simp [add_comm]
  rw [hs0,hs1,hEq] at hwind
  have heC:(e:ℂ)=1:=by
    apply mul_left_cancel₀ two_pi_I_ne_zero
    linear_combination -hwind
  have he1:e=1:=by exact_mod_cast heC
  have hJp:∀z∈S B.h,J (z+1)=J z+1:=by simpa [he1] using Jp
  have hJi:InjOn J (S B.h):=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=B.fibers z hz w hw (by rw [←Je _ hz,←Je _ hw,he])
    have hN:J w=J z+n:=by rw [hn,actual_nested_lift_period_int hJp z hz n]
    have hnC:(n:ℂ)=0:=by linear_combination -hN -he
    have hn0:n=0:=by exact_mod_cast hnC
    simpa [hn0] using hn.symm
  refine ⟨J,Jd,Jm,hJi,Je,hJp,subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨Jm hz,by change A.P (J z)∉T;rw [Je _ hz];exact (B.chart.af.maps hz).2⟩
  · intro z hz
    obtain ⟨w,hw,he⟩:=B.chart.af.surj _ ⟨(A.chart.af.maps hz.1).1,hz.2⟩
    obtain ⟨n,hn⟩:=A.fibers _ (Jm hw) z hz.1 ((Je _ hw).trans he)
    exact ⟨w+n,CanonicalIdeal.add_mem hw n,(actual_nested_lift_period_int hJp w hw n).trans hn.symm⟩

/-- The same physical outer domain implies a uniform top-height
escape for the true inclusion lift. The old and new canonical
height functions are continuous even across the compact obstacles. -/
theorem actual_nested_ring_upper_escape {U K T:Set ℂ}(hU:IsOpen U)
    (hK:IsCompact K)(hT:IsCompact T)(hKU:K⊆U)(hTU:T⊆U)
    (A:RingCoordinates U K)(B:RingCoordinates U T){J:ℂ→ℂ}
    (Jm:MapsTo J (S B.h) (S A.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    {r:ℝ}(hr:0<r)(hrA:r<A.h):
    ∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im := by
  obtain ⟨u,uc,uT,uOut,uInt,uEq,_⟩:=actual_canonical_ring_height_function hU hT hTU B
  obtain ⟨C,hCc,hCU,hBound⟩:=actual_one_hole_outer_height hK hU hKU A.chart.af hr hrA
  let D:=C∪T
  have hDc:IsCompact D:=hCc.union hT
  obtain ⟨a,ha,hMax⟩:=hDc.exists_isMaxOn (show D.Nonempty from by
    -- A point in C exists, e.g. the old chart's height r/2.
    exact ⟨A.P ((r/2:ℝ)*Complex.I),Or.inl (hBound _ (by simp [S,hr,show r/2<A.h by linarith]) (by simp;linarith))⟩)
    uc.continuousOn
  have huMax:u a<1:=by
    have haU: a∈U:=(union_subset hCU hTU) ha
    by_cases h:a∈T
    · rw [uT _ h];norm_num
    · exact (uInt _ ⟨haU,h⟩).2
  let δ:=B.h*(1-u a)/2
  have hδ:0<δ:=by dsimp [δ];exact half_pos (mul_pos B.chart.af.h_pos (sub_pos.mpr huMax))
  refine ⟨δ,hδ,fun z hz hTop=>?_⟩
  by_contra! hn
  have hP:B.P z∈D:=Or.inl (Je _ hz ▸ hBound (J z) (Jm hz) hn)
  have hLe:=hMax hP
  change u (B.P z)≤u a at hLe
  rw [uEq _ hz] at hLe
  have hLe':z.im≤u a*B.h:=(div_le_iff₀ B.chart.af.h_pos).mp hLe
  dsimp [δ] at hTop
  nlinarith [mul_pos B.chart.af.h_pos (sub_pos.mpr huMax)]

end GeneralMultibrot.ActualDLRealAttachment
