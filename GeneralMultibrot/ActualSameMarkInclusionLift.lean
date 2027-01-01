/-
Private all-degree Multibrot AL1.1 smaller-hole inclusion. The target
strip lift of a genuine holomorphic map with the SAME physical ordinary
log marking has exactly deck increment +1, even if F is not proper or
injective globally. The end label is selected by a genuine low collar.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
public import GeneralMultibrot.CanonicalSingleHoleFibers

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualSameMarkInclusionLift
set_option maxHeartbeats 1800000

/-- Continuous integer-valued real difference is constant on its true
connected chart domain. -/
private theorem integer_constant {X:Type*}[TopologicalSpace X]{S:Set X}{f:X→ℝ}
    (hS:IsPreconnected S)(hf:ContinuousOn f S)(hInt:∀z∈S,∃n:ℤ,f z=n)
    {a b:X}(ha:a∈S)(hb:b∈S):f a=f b:=by
  have step(u v:X)(hu:u∈S)(hv:v∈S)(h:f u<f v):False:=by
    obtain ⟨m,hm⟩:=hInt u hu
    obtain ⟨n,hn⟩:=hInt v hv
    have hmn:m<n:=by exact_mod_cast (hm ▸ (hn ▸ h))
    have hmn':(m:ℝ)+1≤(n:ℝ):=by exact_mod_cast (show m+1≤n by omega)
    have hMid:(m:ℝ)+1/2∈Icc (f u) (f v):=⟨by rw [hm];linarith,by rw [hn];linarith⟩
    obtain ⟨w,hw,he⟩:=(hS.image _ hf).ordConnected.out
      (mem_image_of_mem f hu) (mem_image_of_mem f hv) hMid
    obtain ⟨k,hk⟩:=hInt w hw
    rw [hk] at he
    have h1:m<k:=by exact_mod_cast (show (m:ℝ)<(k:ℝ) by linarith)
    have h2:k<m+1:=by exact_mod_cast (show (k:ℝ)<(m:ℝ)+1 by linarith)
    omega
  exact le_antisymm (not_lt.mp (step b a hb ha)) (not_lt.mp (step a b ha hb))

/-- Exact same-physical-mark inclusion lift and true low-end transport.
This is not a covering-equivalence theorem and allows arbitrary local
holomorphic immersions on the punctured physical source. -/
theorem actual_same_mark_low_inclusion_lift {X Y:Set ℂ}{N N':Filter ℂ}
    {P Q F θ θ':ℂ→ℂ}{h k:ℝ}(A₀:UniversalEnd X N θ P h)(B:UniversalEnd Y N' θ' Q k)
    (Fd:DifferentiableOn ℂ F X)(Fm:MapsTo F X Y)(hMark:∀x∈X,θ x=θ' (F x))
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→F (P z)∈O):
    ∃ T:ℂ→ℂ,DifferentiableOn ℂ T (S h)∧MapsTo T (S h) (S k)∧
      (∀z∈S h,Q (T z)=F (P z))∧(∀z∈S h,T (z+1)=T z+1)∧
      ∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η:=by
  let A:=A₀.af
  obtain ⟨ε,hε,hInj⟩ := B.af.inj
  let r := min ε k/2
  have hr : 0<r := half_pos (lt_min hε B.af.h_pos)
  have hrε : r<ε := (half_lt_self (lt_min hε B.af.h_pos)).trans_le (min_le_left _ _)
  have hrk : r<k := (half_lt_self (lt_min hε B.af.h_pos)).trans_le (min_le_right _ _)
  obtain ⟨O,hO,hOlow⟩ := B.onto (r/2) (half_pos hr)
  obtain ⟨δ,hδ,hFnear⟩ := hEnd O hO
  let τ := min δ h/2
  have hτ : 0<τ := half_pos (lt_min hδ A.h_pos)
  have hτδ : τ<δ := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_left _ _)
  have hτh : τ<h := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_right _ _)
  let a : ℂ := (τ/2:ℝ)*I
  have haτ : a∈S τ := by simp [a,S,hτ]
  have hτsub : S τ⊆S h := fun z hz=>⟨hz.1,hz.2.trans hτh⟩
  have ha : a∈S h := hτsub haτ
  have hF : ∀ z∈S τ,∃ b∈S (min (r/2) k),Q b=F (P z) := fun z hz=>
    hOlow ⟨hFnear z (hτsub hz) (hz.2.trans hτδ),Fm (A.maps (hτsub hz))⟩
  obtain ⟨b,hb,hQb⟩ := hF a haτ
  have hb' : b∈S k := ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩
  have hbLow : b.im<r/2 := hb.2.trans_le (min_le_left _ _)
  obtain ⟨T,Td,Tm,Te₀,Ta⟩:=B.af.lift (S h) (isOpen_S h) (convex_S h)
    (F∘P) (Fd.comp A.diff A.maps) (Fm.comp A.maps) a ha b hb' hQb
  have Te:∀z∈S h,Q (T z)=F (P z):=Te₀
  have hSmall : ∀ z∈S τ,(T z).im<r := by
    intro z hz
    by_contra! hz'
    have hCont : ContinuousOn (fun w=>(T w).im) (S τ) :=
      continuous_im.comp_continuousOn (Td.continuousOn.mono hτsub)
    obtain ⟨w,hw,hwr⟩ := (convex_S τ).isPreconnected.intermediate_value haτ hz hCont
      (show r∈Icc (T a).im (T z).im from ⟨by rw [Ta];linarith, hz'⟩)
    change (T w).im=r at hwr
    obtain ⟨v,hv,hvQ⟩ := hF w hw
    obtain ⟨n,hn⟩ := hInj (T w) (Tm (hτsub hw)) v ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
      (by rw [hwr];exact hrε) (lt_trans (hv.2.trans_le (min_le_left _ _)) (lt_trans (half_lt_self hr) hrε))
      ((Te _ (hτsub hw)).trans hvQ.symm)
    have he := congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rw [hwr] at he
    linarith [hv.2.trans_le (min_le_left (r/2) k)]
  have hLow : ∀ η>0,∃ δ'>0,∀ z∈S h,z.im<δ'→(T z).im<η := by
    intro η hη
    obtain ⟨O',hO',hO'low⟩ := B.onto (min η (r/2)) (lt_min hη (half_pos hr))
    obtain ⟨δ',hδ',hFnear'⟩ := hEnd O' hO'
    refine ⟨min δ' τ,lt_min hδ' hτ,?_⟩
    intro z hz hzi
    have hzτ : z∈S τ := ⟨hz.1,hzi.trans_le (min_le_right _ _)⟩
    obtain ⟨v,hv,hvQ⟩ := hO'low ⟨hFnear' _ hz (hzi.trans_le (min_le_left _ _)),Fm (A.maps hz)⟩
    have hvk : v∈S k := ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
    have hvη : v.im<η := hv.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hvε : v.im<ε :=
      hv.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)) |>.trans ((half_lt_self hr).trans hrε)
    obtain ⟨n,hn⟩ := hInj (T z) (Tm hz) v hvk ((hSmall _ hzτ).trans hrε) hvε
      ((Te _ hz).trans hvQ.symm)
    have he := congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rwa [←he]
  have ha1 : a+1∈S τ := by simpa using CanonicalIdeal.add_mem haτ 1
  have hQ : Q (T a)=Q (T (a+1)) := by
    rw [Te _ ha,Te _ (hτsub ha1),A.period _ ha]
  obtain ⟨e,he⟩ := hInj (T a) (Tm ha) (T (a+1)) (Tm (hτsub ha1))
    ((hSmall _ haτ).trans hrε) ((hSmall _ ha1).trans hrε) hQ
  have hperiod : ∀ z∈S h,T (z+1)=T z+e := B.af.uniq (convex_S h).isPreconnected
    (Td.continuousOn.comp (by fun_prop) (fun z hz=>by simpa using CanonicalIdeal.add_mem hz 1))
    (Td.continuousOn.add continuousOn_const)
    (fun z hz=>Tm (by simpa using CanonicalIdeal.add_mem hz 1))
    (fun z hz=>by
      rw [B.af.per (Tm hz) e,Te _ hz,Te _ (by simpa using CanonicalIdeal.add_mem hz 1),A.period _ hz])
    ha he
  obtain ⟨ls,lsd,lse,lsp⟩:=A₀.log_mark
  obtain ⟨lt,ltd,lte,ltp⟩:=B.log_mark
  let Δ:ℂ→ℝ:=fun z=>(lt (T z)-ls z).im/(2*Real.pi)
  have hΔ:ContinuousOn Δ (S h):=
    (continuous_im.comp_continuousOn ((ltd.continuousOn.comp Td.continuousOn Tm).sub lsd.continuousOn)).div_const _
  have hInt:∀z∈S h,∃n:ℤ,Δ z=n:=by
    intro z hz
    have hExp:exp (lt (T z))=exp (ls z):=by
      rw [lte _ (Tm hz),Te _ hz,lse _ hz,hMark _ (A.maps hz)]
    obtain ⟨n,hn⟩:=exp_eq_exp_iff_exists_int.mp hExp
    refine ⟨n,?_⟩
    have hdiff:lt (T z)-ls z=(n:ℂ)*(2*π*I):=by linear_combination hn
    change (lt (T z)-ls z).im/(2*Real.pi)=(n:ℝ)
    rw [hdiff]
    simp [Complex.mul_im,Complex.mul_re] <;> field_simp [Real.pi_ne_zero]
  have hC:=integer_constant (convex_S h).isPreconnected hΔ hInt (hτsub ha1) ha
  have hCycle:Δ (a+1)=Δ a+(1-(e:ℝ)):=by
    dsimp [Δ]
    rw [hperiod a ha,log_period_int ltp (Tm ha) e,lsp a ha]
    simp [Complex.sub_im,Complex.mul_im,Complex.mul_re]
    field_simp [Real.pi_ne_zero]
    ring
  have hE:(e:ℝ)=1:=by linarith [hC,hCycle]
  have he':e=1:=by exact_mod_cast hE
  exact ⟨T,Td,Tm,Te,fun z hz=>by rw [hperiod z hz,he',Int.cast_one],hLow⟩

end GeneralMultibrot.ActualSameMarkInclusionLift
