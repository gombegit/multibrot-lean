/-
Exact global/local ordinary real mark square for the H4 prefix
return. The two genuinely lifted physical return germs coincide
in the same MULTI-hole target cover; only its actual low-collar
integer injectivity is used. Their real boundary lifts differ by
one integer on the entire real line. Centering at the same actual
old access cancels that integer and preserves all integral bands.
-/
module
public import GeneralMultibrot.ActualDLH4OrdinaryBand
public import GeneralMultibrot.ActualDLGlobalReturnRingCover
public import GeneralMultibrot.ActualDLTranslatedSideCalibration

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalActualALCoverPinning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- Equal actual low physical germs in a genuine annular end of an
arbitrary multi-hole surface yield a constant real integer deck.
No global cyclic fiber property is assumed for this surface. -/
theorem actual_low_AF_real_deck {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h){p q:ℝ→ℝ}(pc:Continuous p)(qc:Continuous q)
    {α β:ℝ→ℝ→ℂ}
    (hα:∀x,Tendsto (α x) (𝓝[>] (0:ℝ)) (𝓝 (p x:ℂ)))
    (hβ:∀x,Tendsto (β x) (𝓝[>] (0:ℝ)) (𝓝 (q x:ℂ)))
    (hPhys:∀x,∀ᶠ t:ℝ in 𝓝[>] 0,α x t∈S h∧β x t∈S h∧P (α x t)=P (β x t)):
    ∃j:ℤ,∀x:ℝ,p x=q x+j:=by
  obtain ⟨ε,hε,hInj⟩:=A.inj
  have hInt:∀x:ℝ,∃j:ℤ,p x-q x=j:=by
    intro x
    have hL:Tendsto (fun t=> (α x t-β x t).re) (𝓝[>] (0:ℝ)) (𝓝 (p x-q x)):=by
      simpa only [Function.comp_def,Complex.sub_re,Complex.ofReal_re] using
        continuous_re.continuousAt.tendsto.comp ((hα x).sub (hβ x))
    have hAL:∀ᶠ t in 𝓝[>] (0:ℝ),(α x t).im<ε:=
      (continuous_im.continuousAt.tendsto.comp (hα x)).eventually (gt_mem_nhds (by simpa using hε))
    have hBL:∀ᶠ t in 𝓝[>] (0:ℝ),(β x t).im<ε:=
      (continuous_im.continuousAt.tendsto.comp (hβ x)).eventually (gt_mem_nhds (by simpa using hε))
    have hEv:∀ᶠ t:ℝ in 𝓝[>] 0,(α x t-β x t).re∈range ((↑):ℤ→ℝ):=by
      filter_upwards [hPhys x,hAL,hBL] with t ht ha hb
      obtain ⟨j,hj⟩:=hInj _ ht.2.1 _ ht.1 hb ha ht.2.2.symm
      exact ⟨j,by rw [hj,add_sub_cancel_left,Complex.intCast_re]⟩
    obtain ⟨n,hn⟩:=Real.isClosed_range_intCast.mem_of_tendsto hL hEv
    exact ⟨n,hn.symm⟩
  obtain ⟨j,hj⟩:=hInt 0
  refine ⟨j,fun y=>?_⟩
  have he:=GeneralMultibrot.PrimitiveAccessExhaustion.integer_continuous_constant
    (show IsPreconnected (univ:Set ℝ) from isPreconnected_univ) (pc.sub qc).continuousOn
    (fun x _=>hInt x) (mem_univ y) (mem_univ (0:ℝ))
  change p y-q y=p 0-q 0 at he
  rw [hj] at he;linarith

/-- The actual physical earlier local return vs. original
global two-end return has precisely one real deck offset in the
chosen target ordinary chart. The maps ρ,σ are the literal cap
immersions of the original two surfaces. -/
theorem actual_H4_local_global_return_marks {U X V K Y Y':Set ℂ}{N N':Filter ℂ}
    (A:RingCoordinates U X)(B:RingCoordinates V K)
    {P Q ρ σ F f:ℂ→ℂ}{h k:ℝ}(HT:AF Y' N' Q k)
    (Es:EndTransport A.P P ρ A.h h)(Et:EndTransport B.P Q σ B.h k)
    (C:MarkedCoverIso P Q F h k){D:ℕ}(R:ActualWaveReturnCover A B f D)
    (hComm:∀z∈U\X,F (ρ z)=σ (f z)):
    ∃j:ℤ,∀x:ℝ,C.b (Es.k x)=Et.k (R.ν x)+j:=by
  let α:ℝ→ℝ→ℂ:=fun x t=>C.T (Es.T (vert x t))
  let β:ℝ→ℝ→ℂ:=fun x t=>Et.T (R.F (vert x t))
  have hEs:∀x:ℝ,Tendsto Es.T (𝓝[S A.h] (x:ℂ)) (𝓝[S h] (Es.k x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨Es.low x,eventually_mem_nhdsWithin.mono Es.m⟩
  have hR:∀x:ℝ,Tendsto R.F (𝓝[S A.h] (x:ℂ)) (𝓝[S B.h] (R.ν x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨R.νL x,eventually_mem_nhdsWithin.mono R.Fm⟩
  have hα:∀x,Tendsto (α x) (𝓝[>] (0:ℝ)) (𝓝 (C.b (Es.k x):ℂ)):=fun x=>
    (C.blo _).comp ((hEs x).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))
  have hβ:∀x,Tendsto (β x) (𝓝[>] (0:ℝ)) (𝓝 (Et.k (R.ν x):ℂ)):=fun x=>
    (Et.low _).comp ((hR x).comp (actual_lower_strip_radial_tendsto A.chart.af.h_pos x))
  have hPhys:∀x,∀ᶠ t:ℝ in 𝓝[>] 0,α x t∈S k∧β x t∈S k∧Q (α x t)=Q (β x t):=by
    intro x
    filter_upwards [Ioo_mem_nhdsGT A.chart.af.h_pos] with t ht
    have hz:=vert_mem (a:=x) ht
    refine ⟨C.Tm (Es.m hz),Et.m (R.Fm hz),?_⟩
    dsimp [α,β]
    rw [C.phys _ (Es.m hz),Es.c _ hz,Et.c _ (R.Fm hz),R.Fe _ hz,hComm _ (A.chart.af.maps hz)]
  have hCb:Continuous C.b:=C.bm.monotone.continuous_of_surjective (fun z=>⟨C.a z,C.ba z⟩)
  exact actual_low_AF_real_deck HT (hCb.comp Es.kc) (Et.kc.comp R.νc) hα hβ hPhys

/-- A degree-one increasing real mark change preserves integer
centered bands. It need not be a literal affine angle chart. -/
theorem actual_integer_band_under_real_degree_one {g:ℝ→ℝ}(gm:StrictMono g)
    (gp:∀x,g (x+1)=g x+1)(u v:ℝ)(M:ℕ):
    |g u-g v|≤(M:ℝ)↔|u-v|≤(M:ℝ):=by
  have hDeck:∀x:ℝ,∀n:ℤ,g (x+n)=g x+n:=by
    intro x n
    simpa using actual_real_return_integer_period (D:=1) (by simpa using gp) x n
  have hP:g (v+(M:ℝ))=g v+M:=by simpa using hDeck v (M:ℤ)
  have hN:g (v-(M:ℝ))=g v-M:=by simpa [sub_eq_add_neg] using hDeck v (-(M:ℤ))
  rw [abs_le,abs_le]
  constructor
  · intro h
    have h1:v-(M:ℝ)≤u:=gm.le_iff_le.1 (by rw [hN];linarith [h.1])
    have h2:u≤v+(M:ℝ):=gm.le_iff_le.1 (by rw [hP];linarith [h.2])
    exact ⟨by linarith,by linarith⟩
  · intro h
    have h1:g (v-(M:ℝ))≤g u:=gm.monotone (by linarith [h.1])
    have h2:g u≤g (v+(M:ℝ)):=gm.monotone (by linarith [h.2])
    rw [hN] at h1;rw [hP] at h2
    exact ⟨by linarith,by linarith⟩

/-- The actual centered original global mark band implies the true
local return mark band, because the shared deck offset cancels. -/
theorem actual_H4_centered_local_return_band
    {μ ν g:ℝ→ℝ}(gm:StrictMono g)(gp:∀x,g (x+1)=g x+1)
    {j:ℤ}(hEq:∀x,μ x=g (ν x)+j)(x a:ℝ)(M:ℕ)
    (h:|μ x-μ a|≤(M:ℝ)):|ν x-ν a|≤(M:ℝ):=by
  apply (actual_integer_band_under_real_degree_one gm gp (ν x) (ν a) M).mp
  rw [hEq,hEq] at h
  have he:g (ν x)-g (ν a)=g (ν x)+j-(g (ν a)+j):=by ring
  rwa [he]

end GeneralMultibrot.ActualDLRealAttachment
