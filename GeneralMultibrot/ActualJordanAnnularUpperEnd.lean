/-
Private general-degree Multibrot. The genuine oriented upper lift
extends by checked analytic strip reflection. Every upper ordinary
phase has a unique physical landing on the actual Jordan host
boundary; phase correspondence is increasing degree one.
-/
module
public import GeneralMultibrot.ActualJordanAnnularOuterLift
public import GeneralMultibrot.AnalyticStripBoundaryMarking
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph
public import GeneralMultibrot.ActualDynamicalRayOrder
public import GeneralMultibrot.ActualCoLandingPeriod

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticStripBoundaryMarking
open GeneralMultibrot.ActualJordanAnnularOuterLift GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualJordanAnnularUpperEnd
set_option maxHeartbeats 2200000

lemma actual_degree_one_increasing_surjective {u:ℝ→ℝ} (hc:Continuous u)
    (hp:∀t:ℝ,u (t+1)=u t+1) : Surjective u := by
  have hInt:∀k:ℤ,u (k:ℝ)=u 0+k:=by
    intro k
    induction k using Int.induction_on with
    | zero=>simp
    | succ n ih=>
      push_cast at ih ⊢
      rw [hp,ih]
      ring
    | pred n ih=>
      push_cast at ih ⊢
      have h:=hp ((-n:ℤ)-1)
      push_cast at h
      rw [show -(n:ℝ)-1+1=-(n:ℝ) by ring,ih] at h
      linarith
  intro t
  let k:ℤ:=⌊t-u 0⌋
  have h₁:u (k:ℝ)≤t:=by rw [hInt];dsimp [k];linarith [Int.floor_le (t-u 0)]
  have h₂:t≤u ((k:ℝ)+1):=by rw [hp,hInt];dsimp [k];linarith [Int.lt_floor_add_one (t-u 0)]
  obtain ⟨s,hs,he⟩:=intermediate_value_Icc (by linarith : (k:ℝ)≤k+1) hc.continuousOn ⟨h₁,h₂⟩
  exact ⟨s,he⟩

/-- Full cyclic phase of the upper boundary: every physical frontier
point is obtained, and every upper ordinary phase has its full
two-dimensional approach limit in the genuine physical plane. -/
theorem actual_jordan_annular_upper_boundary {U K:Set ℂ} {R:ℂ→ℂ} {h:ℝ}
    (hh:0<h) (L:JordanOuterLift U K R h) :
    ∃u:ℝ→ℝ,Continuous u∧StrictMono u∧Surjective u∧(∀s:ℝ,u (s+1)=u s+1)∧
      (∀s:ℝ,Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 (L.g (phaseAngle (u s)))))∧
      (∀s:ℝ,L.g (phaseAngle (u s))∈frontier U)∧
      (∀z∈frontier U,∃s:ℝ,L.g (phaseAngle (u s))=z) := by
  let m:=L.m
  have hm:0<m:=L.mPos
  let F:ℂ→ℂ:=fun z=>(h:ℂ)-L.T ((m:ℂ)-z)
  have hFlip:MapsTo (fun z:ℂ=>(m:ℂ)-z) (verticalStrip m) (verticalStrip m):=by
    intro z hz
    change 0<m-z.re∧m-z.re<m
    constructor <;> linarith [hz.1,hz.2]
  have hFd:DifferentiableOn ℂ F (verticalStrip m):=
    (differentiableOn_const (h:ℂ)).sub (L.Tdiff.comp (by fun_prop) hFlip)
  have hFp:∀z∈verticalStrip m,∀n:ℤ,F (z+(n:ℂ)*I)=F z+(n:ℂ)*I:=by
    intro z hz n
    dsimp [F]
    rw [show (m:ℂ)-(z+(n:ℂ)*I)=((m:ℂ)-z)+(-n:ℤ)*I by push_cast;ring,L.Tperiod _ (hFlip hz) (-n)]
    push_cast;ring
  have hFpos:∀z∈verticalStrip m,0<(F z).re:=by
    intro z hz
    change 0<h-(L.T ((m:ℂ)-z)).re
    exact sub_pos.mpr (L.Tmap (hFlip hz)).2
  have hFi:InjOn F (verticalStrip m):=by
    intro z hz w hw e
    have e':L.T ((m:ℂ)-z)=L.T ((m:ℂ)-w):=by dsimp [F] at e;linear_combination -e
    exact sub_right_injective (L.Tinj (hFlip hz) (hFlip hw) e')
  have hFlower:∀ε>0,∃δ>0,∀z∈verticalStrip m,z.re<δ→(F z).re<ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hT⟩:=L.Tupper ε hε
    refine ⟨δ,hδ,fun z hz hlt=>?_⟩
    have e:=hT _ (hFlip hz) (show m-δ<((m:ℂ)-z).re by simp;linarith)
    change h-(L.T ((m:ℂ)-z)).re<ε
    linarith
  obtain ⟨E,hEc,hEd,hEF,hEi,hEaxis,hEper,hEmono,_,hEneg⟩:=
    actual_angular_lift hm hFd hFp hFpos hFlower hFi
  let A:ℝ→ℝ:=fun t=>(E ((t:ℂ)*I)).im
  have hAc:Continuous A:=continuous_im.comp (hEc.comp (by fun_prop))
  have hAp:∀t:ℝ,A (t+1)=A t+1:=by
    intro t
    have e:=congrArg Complex.im (hEper t)
    simpa [A] using e
  have hAs:=actual_degree_one_increasing_surjective hAc hAp
  let eA:ℝ≃oℝ:=OrderIso.ofBijective A ⟨hEmono.injective,hAs⟩ (fun a b=>hEmono.le_iff_le)
  let u:ℝ→ℝ:=fun s=> -eA.symm (-s)
  have huc:Continuous u:=(eA.symm.continuous.comp continuous_neg).neg
  have hum:StrictMono u:=fun a b hab=>neg_lt_neg (eA.symm.strictMono (neg_lt_neg hab))
  have hus:Surjective u:=by
    intro t
    refine ⟨-A (-t),?_⟩
    change -eA.symm (-(-eA (-t)))=t
    rw [neg_neg,eA.symm_apply_apply,neg_neg]
  have hup:∀s:ℝ,u (s+1)=u s+1:=by
    intro s
    have e:A (eA.symm (-(s+1))+1)= -s:=by rw [hAp,show A (eA.symm (-(s+1)))=-(s+1) from eA.apply_symm_apply _];ring
    have heq:eA.symm (-(s+1))+1=eA.symm (-s):=hEmono.injective (e.trans (eA.apply_symm_apply _).symm)
    dsimp [u];linarith
  have hAeq:∀s:ℝ,A (-u s)= -s:=by
    intro s
    dsimp [u];rw [neg_neg]
    exact eA.apply_symm_apply _
  have hArg(z:ℂ)(hz:z∈verticalStrip m):((L.a:ℂ)*annularExp z)∈ball (0:ℂ) 1:=by
    apply mem_ball_zero_iff.2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos L.aPos,←L.aNorm]
    exact mul_lt_mul_of_pos_left (annularExp_maps hz).2 L.aPos
  have hAxisArg(t:ℝ):(L.a:ℂ)*annularExp ((m:ℂ)-(t:ℂ)*I)=phaseAngle (-t):=by
    have e:2*(Real.pi:ℂ)*((m:ℂ)-(t:ℂ)*I)=(↑(2*Real.pi*m):ℂ)+(↑(2*Real.pi*(-t)):ℂ)*I:=by push_cast;ring
    rw [annularExp,e,exp_add,←mul_assoc,←Complex.ofReal_exp,←Complex.ofReal_mul,L.aNorm,Complex.ofReal_one,one_mul,phaseAngle]
  let B:=stripBand (-m/2) (m/2)
  have hBo:IsOpen B:=stripBand_open _ _
  let P:=DifferentiableOn.toOpenPartialHomeomorph hEd hBo hEi
  have hPS:P.source=B:=by simp [P,B]
  have hPE:∀z:ℂ,P z=E z:=by intro z;simp [P]
  have hLand:∀s:ℝ,Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 (L.g (phaseAngle (u s)))):=by
    intro s
    let t:ℝ:= -u s
    let w0:ℂ:=(t:ℂ)*I
    let y0:ℂ:=E w0
    have hw0:w0∈B:=by change -m/2<w0.re∧w0.re<m/2;simp [w0];constructor <;> linarith
    have hwP:w0∈P.source:=hPS.symm ▸ hw0
    have hy0:y0∈P.target:=by change E w0∈P.target;rw [←hPE];exact P.map_source hwP
    have he0:P.symm y0=w0:=by change P.symm (E w0)=w0;rw [←hPE];exact P.left_inv hwP
    have hyEq:y0=-(s:ℂ)*I:=by
      change E ((t:ℂ)*I)=-(s:ℂ)*I
      rw [hEaxis t,show (E ((t:ℂ)*I)).im= -s from hAeq s]
      push_cast;ring
    let W:ℂ→ℂ:=fun z=>P.symm ((h:ℂ)-z)
    let ν:=𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)
    have hZ:Tendsto (fun z:ℂ=>(h:ℂ)-z) ν (𝓝 y0):=by
      have hC:Continuous (fun z:ℂ=>(h:ℂ)-z):=by fun_prop
      have hZ0:Tendsto (fun z:ℂ=>(h:ℂ)-z) ν (𝓝 ((h:ℂ)-((h:ℂ)+(s:ℂ)*I))):=
        hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [show ((h:ℂ)-((h:ℂ)+(s:ℂ)*I))=y0 by rw [hyEq];ring] at hZ0
      exact hZ0
    have hWL:Tendsto W ν (𝓝 w0):=by
      have hc:=P.continuousOn_symm.continuousAt (P.open_target.mem_nhds hy0)
      rw [←he0]
      exact hc.tendsto.comp hZ
    have hGood:∀ᶠ z in ν,W z∈verticalStrip (m/2)∧R z=L.g ((L.a:ℂ)*annularExp ((m:ℂ)-W z)):=by
      filter_upwards [self_mem_nhdsWithin, hZ.eventually_mem (P.open_target.mem_nhds hy0)] with z hz hZT
      have hwP':W z∈P.source:=P.map_target hZT
      have hwB:W z∈B:=hPS ▸ hwP'
      have hEq:E (W z)=(h:ℂ)-z:=by rw [←hPE];exact P.right_inv hZT
      have hwpos:0<(W z).re:=by
        by_contra! hneg
        rcases lt_or_eq_of_le hneg with hn|he
        · have heNeg: (E (W z)).re<0:=hEneg _ ⟨hwB.1,hn⟩
          rw [hEq] at heNeg
          change h-z.re<0 at heNeg
          linarith [hz.2]
        · have heZero:(E (W z)).re=0:=by
            have ee:W z=((W z).im:ℂ)*I:=by apply Complex.ext <;> simp [he]
            rw [ee,hEaxis]
            simp
          rw [hEq] at heZero
          change h-z.re=0 at heZero
          linarith [hz.2]
      have hwS:W z∈verticalStrip (m/2):=⟨hwpos,hwB.2⟩
      have hwFlip:((m:ℂ)-W z)∈verticalStrip m:=hFlip (show W z∈verticalStrip m from ⟨hwpos,hwB.2.trans_le (by linarith)⟩)
      have hF:=hEF hwS
      change E (W z)=(h:ℂ)-L.T ((m:ℂ)-W z) at hF
      rw [hEq] at hF
      have hzT:z=L.T ((m:ℂ)-W z):=by linear_combination -hF
      exact ⟨hwS,(congrArg R hzT).trans (L.Tphysical _ hwFlip)⟩
    let V:ℂ→ℂ:=fun z=>(L.a:ℂ)*annularExp ((m:ℂ)-W z)
    have hVc:Continuous (fun w:ℂ=>(L.a:ℂ)*annularExp ((m:ℂ)-w)):=by unfold annularExp;fun_prop
    have hVL:Tendsto V ν (𝓝 (phaseAngle (u s))):=by
      have e:=hVc.continuousAt.tendsto.comp hWL
      change Tendsto V ν (𝓝 ((L.a:ℂ)*annularExp ((m:ℂ)-w0))) at e
      rw [show (L.a:ℂ)*annularExp ((m:ℂ)-w0)=phaseAngle (u s) by dsimp [w0,t];rw [hAxisArg,neg_neg]] at e
      exact e
    have hVin:∀ᶠ z in ν,V z∈closedBall (0:ℂ) 1:=hGood.mono fun z hz=>ball_subset_closedBall
      (hArg _ (hFlip (show W z∈verticalStrip m from ⟨hz.1.1,hz.1.2.trans_le (by linarith)⟩)))
    have hsDisk:phaseAngle (u s)∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.mpr (norm_phaseAngle _).le
    have hVL':Tendsto V ν (𝓝[closedBall (0:ℂ) 1] (phaseAngle (u s))):=tendsto_nhdsWithin_iff.mpr ⟨hVL,hVin⟩
    have hG0:Tendsto L.g (𝓝[closedBall (0:ℂ) 1] (phaseAngle (u s))) (𝓝 (L.g (phaseAngle (u s)))):=L.gcont _ hsDisk
    have hGlim:Tendsto (fun z=>L.g (V z)) ν (𝓝 (L.g (phaseAngle (u s)))):=hG0.comp hVL'
    exact hGlim.congr' (hGood.mono fun z hz=>hz.2.symm)
  have hGfront:BijOn L.g (sphere (0:ℂ) 1) (frontier U):=by
    have hgi:InjOn L.g (closedBall (0:ℂ) 1):=by
      intro z hz w hw e
      have he:L.e ⟨z,hz⟩=L.e ⟨w,hw⟩:=Subtype.ext (by rw [L.eEq,L.eEq,e])
      exact congrArg Subtype.val (L.e.injective he)
    exact TauCeti.bijOn_sphere_frontier L.gcont L.gdiff (hgi.mono sphere_subset_closedBall) L.gbij
  refine ⟨u,huc,hum,hus,hup,hLand,fun s=>hGfront.mapsTo (mem_sphere_zero_iff_norm.2 (norm_phaseAngle _)),?_⟩
  intro z hz
  obtain ⟨w,hw,he⟩:=hGfront.surjOn hz
  obtain ⟨s,hs⟩:=exists_real_angle (mem_sphere_zero_iff_norm.1 hw)
  obtain ⟨t,ht⟩:=hus s
  exact ⟨t,by rw [ht,hs,he]⟩

end GeneralMultibrot.ActualJordanAnnularUpperEnd
