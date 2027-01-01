/-
Full ordinary inner boundary of an actual annular chart when its
physical inner disk is an analytic interior level of a separate
actual annulus. Exact fibers, full two-dimensional limits and
holomorphic continuation across every ideal boundary point.
-/
module
public import GeneralMultibrot.ActualLevelInnerReflected
public import GeneralMultibrot.ActualAnnularOrderedGateCuts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualLevelInnerReflected GeneralMultibrot.ActualJordanAnnularUpperEnd
namespace GeneralMultibrot.ActualLevelInnerBoundary
set_option maxHeartbeats 6000000

/-- From the reflected analytic transition, extract the genuine
full inner limit circle and local analytic continuations of the
same physical chart. The continuation is not assumed. -/
theorem actual_inner_level_full_boundary {U K U0 K0:Set ℂ} (hU:IsOpen U)
    (hK:IsCompact K) (C:RingCoordinates U K) (M:MarkedRingHeight C)
    (hU0:IsOpen U0) (hK0:IsCompact K0) (hKn:K0.Nonempty)
    (D:RingCoordinates U0 K0) (N:MarkedRingHeight D) {s:ℝ}
    (hs:0<s) (hs1:s<1) (hExact:K={z:ℂ|N.u z≤s}) :
    let R:ℂ→ℂ:=fun z=>C.P (I*z)
    ∃ Q:ℝ→ℂ,Continuous Q∧range Q={z:ℂ|N.u z=s}∧
      (∀x y:ℝ,Q x=Q y↔∃n:ℤ,y=x+n)∧
      (∀x:ℝ,Tendsto R (𝓝[verticalStrip C.h] ((x:ℂ)*I)) (𝓝 (Q x)))∧
      (∀x:ℝ,∃O:Set ℂ,IsOpen O∧(x:ℂ)*I∈O∧
        ∃g:ℂ→ℂ,DifferentiableOn ℂ g O∧g ((x:ℂ)*I)=Q x∧EqOn g R (O∩verticalStrip C.h)):=by
  let R:ℂ→ℂ:=fun z=>C.P (I*z)
  let E:ℂ→ℂ:=fun z=>D.P (I*(z+((s*D.h:ℝ):ℂ)))
  obtain ⟨b,hb,T,hTc,hTd,hTi,hEd,hTm,hTE,hT0,hTp,hTmono,hTder,hTneg⟩:=
    actual_inner_level_reflection hU hK C M hU0 hK0 hKn D N hs hs1 hExact
  let A:ℝ→ℝ:=fun t=>(T ((t:ℂ)*I)).im
  have hAc:Continuous A:=continuous_im.comp (hTc.comp (by fun_prop))
  have hAp:∀t:ℝ,A (t+1)=A t+1:=fun t=>by simpa [A] using congrArg Complex.im (hTp t)
  have hAs:=actual_degree_one_increasing_surjective hAc hAp
  let eA:ℝ≃oℝ:=OrderIso.ofBijective A ⟨hTmono.injective,hAs⟩ (fun x y=>hTmono.le_iff_le)
  let u:ℝ→ℝ:=eA.symm
  have huc:Continuous u:=eA.symm.continuous
  have hum:StrictMono u:=eA.symm.strictMono
  have hus:Surjective u:=eA.symm.surjective
  have hAeq(t:ℝ):A (u t)=t:=eA.apply_symm_apply t
  have hup(t:ℝ):u (t+1)=u t+1:=by
    apply hTmono.injective
    change A (u (t+1))=A (u t+1)
    rw [hAeq,hAp,hAeq]
  have hper:Periodic (fun t=>u t-t) (1:ℝ):=by
    intro t;change u (t+1)-(t+1)=u t-t;rw [hup];ring
  have huInt(t:ℝ)(n:ℤ):u (t+n)=u t+n:=by
    have he:=hper.int_mul n t
    simp only [mul_one] at he
    change u (t+n)-(t+n)=u t-t at he
    linarith
  let Q:ℝ→ℂ:=fun t=>E ((u t:ℂ)*I)
  let B:=stripBand (-b) b
  have hBo:IsOpen B:=stripBand_open _ _
  have hAxis(t:ℝ):(t:ℂ)*I∈B:=by
    change -b<((t:ℂ)*I).re∧((t:ℂ)*I).re<b
    simpa using And.intro (neg_lt_zero.mpr hb) hb
  have hQc:Continuous Q:=hEd.continuousOn.comp_continuous ((show Continuous (fun t:ℝ=>(t:ℂ)*I) by fun_prop).comp huc)
    (fun t=>hAxis (u t))
  have hEaxis(t:ℝ):E ((t:ℂ)*I)=levelCurve D s (-t):=by
    dsimp [E,levelCurve]
    congr 1
    push_cast
    linear_combination (t:ℂ)*I_sq
  have hQs:range Q={z:ℂ|N.u z=s}:=by
    obtain ⟨_,_,_,_,_,hImg,_⟩:=actual_level_curve_geometry D N hs hs1
    have hD(t:ℝ):((t:ℂ)+((s*D.h:ℝ):ℂ)*I)∈S D.h:=by
      change 0<((t:ℂ)+((s*D.h:ℝ):ℂ)*I).im∧((t:ℂ)+((s*D.h:ℝ):ℂ)*I).im<D.h
      have h0:=mul_pos hs D.chart.af.h_pos
      have h1:=mul_lt_mul_of_pos_right hs1 D.chart.af.h_pos
      simpa using And.intro h0 h1
    ext z;constructor
    · rintro ⟨t,rfl⟩
      change N.u (E ((u t:ℂ)*I))=s
      rw [hEaxis]
      change N.u (D.P ((-(u t):ℝ)+(s*D.h:ℝ)*I))=s
      rw [N.strip _ (hD (-u t))]
      simpa [D.chart.af.h_pos.ne']
    · intro hz
      obtain ⟨t,ht,he⟩:=hImg.symm ▸ hz
      obtain ⟨x,hx⟩:=hus (-t)
      exact ⟨x,by dsimp [Q];rw [hx,hEaxis,neg_neg,he]⟩
  have hEf(x y:ℝ):E ((x:ℂ)*I)=E ((y:ℂ)*I)↔∃n:ℤ,y=x+n:=by
    rw [hEaxis,hEaxis]
    have hD(t:ℝ):((t:ℂ)+((s*D.h:ℝ):ℂ)*I)∈S D.h:=by
      change 0<((t:ℂ)+((s*D.h:ℝ):ℂ)*I).im∧((t:ℂ)+((s*D.h:ℝ):ℂ)*I).im<D.h
      have h0:=mul_pos hs D.chart.af.h_pos
      have h1:=mul_lt_mul_of_pos_right hs1 D.chart.af.h_pos
      simpa using And.intro h0 h1
    constructor
    · intro he
      obtain ⟨n,hn⟩:=D.fibers _ (hD (-x)) _ (hD (-y)) he
      refine ⟨-n,?_⟩
      have e:=congrArg Complex.re hn
      simp only [add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,sub_zero,add_zero,intCast_re] at e
      push_cast;linarith
    · rintro ⟨n,rfl⟩
      change D.P (((-x:ℝ):ℂ)+((s*D.h:ℝ):ℂ)*I)=D.P (((-(x+(n:ℝ)):ℝ):ℂ)+((s*D.h:ℝ):ℂ)*I)
      rw [show ((-(x+(n:ℝ)):ℝ):ℂ)+((s*D.h:ℝ):ℂ)*I=((-x:ℝ):ℂ)+((s*D.h:ℝ):ℂ)*I+((-n:ℤ):ℂ) by push_cast;ring]
      exact (D.chart.af.per (hD (-x)) (-n)).symm
  have hQf(x y:ℝ):Q x=Q y↔∃n:ℤ,y=x+n:=by
    change E ((u x:ℂ)*I)=E ((u y:ℂ)*I)↔_
    rw [hEf]
    constructor
    · rintro ⟨n,hn⟩;exact ⟨n,hum.injective (hn.trans (huInt x n).symm)⟩
    · rintro ⟨n,rfl⟩;exact ⟨n,huInt x n⟩
  let P:=DifferentiableOn.toOpenPartialHomeomorph hTd hBo hTi
  have hPS:P.source=B:=by simp [P,B]
  have hPT:P.target=T '' B:=by simp [P,B]
  have hPE(z:ℂ):P z=T z:=by simp [P]
  let g:ℂ→ℂ:=E∘P.symm
  have hgd:DifferentiableOn ℂ g P.target:=by
    apply hEd.comp
    · rw [hPT];exact DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hTd hBo hTi
    · intro y hy
      change P.symm y∈B
      rw [←hPS];exact P.map_target hy
  have hEq:EqOn g R (P.target∩verticalStrip C.h):=by
    intro z hz
    have hzS:P.symm z∈B:=hPS ▸ P.map_target hz.1
    have hTz:T (P.symm z)=z:=by rw [←hPE];exact P.right_inv hz.1
    have hPos:0<(P.symm z).re:=by
      by_contra! hn
      rcases lt_or_eq_of_le hn with hn|hn
      · have he:=hTneg _ ⟨hzS.1,hn⟩
        rw [hTz] at he
        linarith [hz.2.1]
      · have ee:P.symm z=((P.symm z).im:ℂ)*I:=by apply Complex.ext <;> simp [hn]
        have h0:(T (P.symm z)).re=0:=by rw [ee,hT0];simp
        rw [hTz] at h0
        linarith [hz.2.1]
    change E (P.symm z)=R z
    have e:R (T (P.symm z))=E (P.symm z):=hTE _ ⟨hPos,hzS.2⟩
    rw [hTz] at e
    exact e.symm
  have hQ_eq(x:ℝ):((x:ℂ)*I)∈P.target∧g ((x:ℂ)*I)=Q x:=by
    let w:ℂ:=(u x:ℂ)*I
    have hw:w∈P.source:=hPS.symm ▸ hAxis (u x)
    have he:T w=(x:ℂ)*I:=by
      change T ((u x:ℂ)*I)=(x:ℂ)*I
      rw [hT0,show (T ((u x:ℂ)*I)).im=x from hAeq x]
    refine ⟨?_,?_⟩
    · rw [←he,←hPE];exact P.map_source hw
    · change E (P.symm ((x:ℂ)*I))=E w
      rw [←he,←hPE,P.left_inv hw]
  refine ⟨Q,hQc,hQs,hQf,?_,fun x=>⟨P.target,P.open_target,(hQ_eq x).1,g,hgd,(hQ_eq x).2,hEq⟩⟩
  intro x
  obtain ⟨hx,he⟩:=hQ_eq x
  have hLim:Tendsto g (𝓝[verticalStrip C.h] ((x:ℂ)*I)) (𝓝 (Q x)):=by
    rw [←he]
    exact (hgd.continuousOn.continuousAt (P.open_target.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (P.open_target.mem_nhds hx)] with z hz hz'
  exact hEq ⟨hz',hz⟩

end GeneralMultibrot.ActualLevelInnerBoundary
