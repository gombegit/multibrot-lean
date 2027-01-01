/-
Canonical actual Jordan ring modulus from the universal
annular cover. Genuine analytic cover degree gives exact
modulus scaling, and same-hole physical outer inclusion gives
the monotone inequality by actual winding-one lift. No
assumed local connectivity of dynamically relevant sets.
-/
module
public import GeneralMultibrot.ActualAnnularHeightDegree
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain
public import GeneralMultibrot.ActualAnnularAnalyticLift
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal (AF)
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.BoundedLocalBranches (strip_open strip_convex)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.AnnularMarking (WindingWitness strip_add_int_deck)
open GeneralMultibrot.ActualAnnularAnalyticLift GeneralMultibrot.ActualAnnularHeightDegree
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualJordanRingHeight
set_option maxHeartbeats 5000000

structure RingCoordinates (U K:Set ℂ) where
  phi : ℂ→ℂ
  theta : ℂ→ℂ
  P : ℂ→ℂ
  h : ℝ
  exteriorPair : ExteriorPair K phi theta
  chart : UniversalEnd (U\K) (𝓝ˢ K) theta P h
  fibers : ∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n

theorem actual_ring_coordinates_exists {U K:Set ℂ} (hU:IsOpen U)
    (hUs:IsSimplyConnected U) (hUb:IsBounded U)
    (hK:IsCompact K) (hKc:IsPreconnected K) (hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial) (hKU:K⊆U):Nonempty (RingCoordinates U K):=by
  obtain ⟨phi,theta,E⟩:=exterior_pair_exists hK hKc hKf hKn
  obtain ⟨P,h,A,hFib,_⟩:=actual_one_hole_universal_end E hK hKn.nonempty hU hUs hUb hKU
  exact ⟨⟨phi,theta,P,h,E,A,hFib⟩⟩

theorem jordan_closure_full_nontrivial {V:Set ℂ} (hV:TauCeti.IsJordanDomain V):
    IsCompact (closure V)∧IsPreconnected (closure V)∧IsPreconnected (closure V)ᶜ∧(closure V).Nontrivial:=by
  have hJ:=hV.isJordanCurve_frontier
  have he:V=TauCeti.filledHull (frontier V)\frontier V:=
    hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hV.isOpen hV.isBounded
  have hcl:closure V=TauCeti.filledHull (frontier V):=
    (congrArg closure he).trans hJ.closure_filledHull_sdiff
  have hFull:IsPreconnected (closure V)ᶜ:=by
    rw [hcl]
    exact (TauCeti.isConnected_compl_filledHull (by rw [Complex.rank_real_complex];exact Cardinal.one_lt_two)
      hJ.isCompact.isBounded).isPreconnected
  obtain ⟨x,hx⟩:=hV.nonempty
  obtain ⟨ε,hε,hB⟩:=Metric.isOpen_iff.1 hV.isOpen x hx
  have hy:x+(ε/2:ℝ)∈V:=hB (by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith)
  have hne:x≠x+(ε/2:ℝ):=by
    intro hh
    have hh':=congrArg Complex.re hh
    simp only [add_re,ofReal_re] at hh'
    linarith
  exact ⟨hV.isCompact_closure,hV.isConnected.isPreconnected.closure,hFull,
    ⟨x,subset_closure hx,x+(ε/2:ℝ),subset_closure hy,hne⟩⟩

theorem actual_jordan_ring_coordinates_exists {U V:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U):Nonempty (RingCoordinates U (closure V)):=by
  obtain ⟨hK,hKc,hKf,hKn⟩:=jordan_closure_full_nontrivial hV
  exact actual_ring_coordinates_exists hU.isOpen hU.isSimplyConnected hU.isBounded hK hKc hKf hKn hNest

def jordanRingHeight {U V:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U):ℝ:=
  (Classical.choice (actual_jordan_ring_coordinates_exists hU hV hNest)).h

theorem jordanRingHeight_pos {U V:Set ℂ} (hU:TauCeti.IsJordanDomain U)
    (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U):
    0 < jordanRingHeight hU hV hNest:=
  (Classical.choice (actual_jordan_ring_coordinates_exists hU hV hNest)).chart.af.h_pos

/-- Exact numeric modulus equality under an actual holomorphic
cover of the whole physical rings with verified full physical
degree. -/
theorem actual_jordan_ring_height_degree {U V U' V':Set ℂ}
    (hU:TauCeti.IsJordanDomain U) (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U)
    (hU':TauCeti.IsJordanDomain U') (hV':TauCeti.IsJordanDomain V') (hNest':closure V'⊆U')
    {F:ℂ→ℂ} {D:ℕ} (hF:Continuous F)
    (Fd:DifferentiableOn ℂ F (U\closure V))
    (Fder:∀z∈U\closure V,deriv F z≠0)
    (Fm:MapsTo F (U\closure V) (U'\closure V')) (Fc:IsCoveringMap Fm.restrict)
    (hFK:MapsTo F (closure V) (closure V'))
    (hCard:∀w∈U'\closure V',{z:ℂ|z∈U\closure V∧F z=w}.ncard=D):
    (D:ℝ)*jordanRingHeight hU hV hNest=jordanRingHeight hU' hV' hNest':=by
  let A:=Classical.choice (actual_jordan_ring_coordinates_exists hU hV hNest)
  let B:=Classical.choice (actual_jordan_ring_coordinates_exists hU' hV' hNest')
  have hEnd:=actual_physical_cover_end_approach A.chart.af hF hFK
  exact actual_full_annular_degree_height A.chart B.chart A.fibers B.fibers
    (hU.isOpen.sdiff isClosed_closure) Fd Fder Fm Fc hEnd hCard

/-- Actual vertical normalized view of a given canonical
horizontal marked ring chart. Winding is the true physical
winding around any point in the compact inner hole. -/
theorem RingCoordinates.vertical_view {U K:Set ℂ} (A:RingCoordinates U K) (hU:IsOpen U) (hK:IsCompact K):
    ∃R:ℂ→ℂ,AnnularStripCover A.h (U\K) R∧
      (∀y∈U\K,∃z∈verticalStrip A.h,R z=y)∧
      (∀z∈verticalStrip A.h,∀w∈verticalStrip A.h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)∧
      (∀a∈K,∀s∈verticalStrip A.h,∃L,WindingWitness (fun t:ℝ=>R (s+(t:ℂ)*I)) a 1 L):=by
  let h:=A.h
  let E:=A.exteriorPair
  let P:=A.P
  let R:ℂ→ℂ:=fun z=>P (I*z)
  have hY:IsOpen (U\K):=hU.sdiff hK.isClosed
  let B:=A.chart.af
  have D:DCov (S h) P (U\K):=⟨B.diff,B.maps,B.deriv_ne,
    fun f fd fm a ha b hb he=>B.lift _ isOpen_ball (convex_ball _ _) f fd fm a ha b hb he⟩
  have Dr:DCov (verticalStrip h) (fun z=>I*z) (S h):=DCov.of_inv
    (strip_open h) (by fun_prop) (by fun_prop) rotate_to_horizontal rotate_to_vertical
    (fun z _=>by linear_combination (-z)*I_sq) (fun z _=>by linear_combination (-z)*I_sq)
  have C':DCov (verticalStrip h) R (U\K):=D.comp (isOpen_S h) (strip_open h) Dr
  have Cp:∀z∈verticalStrip h,R (z+I)=R z:=fun z hz=>by
    change P (I*(z+I))=P (I*z)
    rw [show I*(z+I)=I*z+(-1:ℤ) by push_cast;linear_combination I_sq]
    exact B.per (rotate_to_horizontal hz) (-1)
  have Cr:AnnularStripCover h (U\K) R:=⟨B.h_pos,C'.maps,C'.isCov (strip_open h) hY,C'.diff,C'.der,Cp⟩
  refine ⟨R,Cr,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩:=B.surj _ hy
    refine ⟨-I*z,rotate_to_vertical hz,?_⟩
    dsimp [R]
    congr 1
    linear_combination (-z)*I_sq
  · intro z hz w hw he
    obtain ⟨n,hn⟩:=A.fibers _ (rotate_to_horizontal hz) _ (rotate_to_horizontal hw) he
    refine ⟨-n,?_⟩
    push_cast
    linear_combination (-I)*hn+(w-z)*I_sq
  · intro a ha s hs
    obtain ⟨lam,hlam,hinf⟩:=E.phi_norm
    obtain ⟨M,Md,Me,Mp⟩:=exterior_log_increment E.phi_diff (fun z hz e=>E.phi_maps hz (e ▸ ha)) hlam hinf
    obtain ⟨l,ld,le,lp⟩:=A.chart.log_mark
    have lm:MapsTo l (S h) half:=fun z hz=>by
      have e:=E.theta_maps (B.maps hz).2
      change 1<‖A.theta (P z)‖ at e
      rwa [←le _ hz,norm_exp,Real.one_lt_exp_iff] at e
    have hM:∀z∈S h,exp (M (l z))=P z-a:=fun z hz=>by
      rw [Me _ (lm hz),le _ hz,E.right _ (B.maps hz).2]
    let L:ℝ→ℂ:=fun t=>M (l (I*(s+(t:ℂ)*I)))
    have hpath:∀t:ℝ,s+(t:ℂ)*I∈verticalStrip h:=fun t=>by simpa [verticalStrip,add_re,mul_re] using hs
    refine ⟨L,?_,fun t ht=>hM _ (rotate_to_horizontal (hpath t)),?_⟩
    · dsimp [L]
      exact (Md.continuousOn.comp ld.continuousOn lm).comp (by fun_prop) (fun t _=>rotate_to_horizontal (hpath t))
    · dsimp [L]
      simp only [ofReal_one,ofReal_zero,zero_mul,add_zero,one_mul,Nat.cast_one]
      have e:I*(s+I)=I*s+(-1:ℤ):=by push_cast;linear_combination I_sq
      rw [e,log_period_int lp (rotate_to_horizontal hs)]
      push_cast
      have hh:l (I*s)-(-1)*(2*π*I)=l (I*s)+2*π*I:=by ring
      rw [hh,Mp _ (lm (rotate_to_horizontal hs))]

/-- Monotonicity under a true inclusion of outer neighborhoods
of the same compact inner hole. The physical winding-one lift
is constructed, and the strip inequality proves the result. -/
theorem actual_ring_height_outer_mono {U U' K:Set ℂ}
    (A:RingCoordinates U K) (B:RingCoordinates U' K)
    (hU:IsOpen U) (hU':IsOpen U') (hK:IsCompact K) (hKn:K.Nonempty)
    (hSub:U⊆U'):
    A.h ≤ B.h:=by
  obtain ⟨P,AP,hPs,hPf,hPw⟩:=A.vertical_view hU hK
  obtain ⟨Q,AQ,hQs,hQf,hQw⟩:=B.vertical_view hU' hK
  obtain ⟨a,ha⟩:=hKn
  let s:ℂ:=((A.h/2:ℝ):ℂ)
  have hs:s∈verticalStrip A.h:=by
    change 0 < A.h/2∧A.h/2 < A.h
    constructor <;> linarith [A.chart.af.h_pos]
  obtain ⟨L,hL⟩:=hPw a ha s hs
  have hMap:MapsTo P (verticalStrip A.h) (U'\K):=fun z hz=>⟨hSub (AP.maps hz).1,(AP.maps hz).2⟩
  obtain ⟨T,Td,_,Tm,Te,Tp⟩:=actual_marked_annular_lift AQ hQs hQf
    (fun z hz he=>(AQ.maps hz).2 (he ▸ ha)) (hQw a ha)
    AP.holo hMap AP.period hPf hs hL
  have hBound:=strip_degree_bound A.chart.af.h_pos (show 0 < (1:ℝ) by norm_num) Td Tm
    (by intro z hz;simpa only [Int.cast_one,ofReal_one,one_mul] using Tp z hz 1)
  simpa only [one_mul] using hBound

theorem jordan_ring_height_outer_mono {U U' V:Set ℂ}
    (hU:TauCeti.IsJordanDomain U) (hU':TauCeti.IsJordanDomain U') (hV:TauCeti.IsJordanDomain V)
    (hNest:closure V⊆U) (hNest':closure V⊆U') (hSub:U⊆U'):
    jordanRingHeight hU hV hNest ≤ jordanRingHeight hU' hV hNest':=
  actual_ring_height_outer_mono (Classical.choice (actual_jordan_ring_coordinates_exists hU hV hNest))
    (Classical.choice (actual_jordan_ring_coordinates_exists hU' hV hNest'))
    hU.isOpen hU'.isOpen hV.isCompact_closure hV.nonempty.closure hSub

end GeneralMultibrot.ActualJordanRingHeight
