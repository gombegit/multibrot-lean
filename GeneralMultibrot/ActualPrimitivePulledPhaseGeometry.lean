/- Literal physical phase geometry from a true degree-normalized
covering and its inverse. The bounds are on the actual analytic
end inclusion after the same inverse lift. Every point of the
closed pulled domain (including its exact physical frontier) is
retained; no approximate ray or invented phase correspondence. -/
module
public import GeneralMultibrot.ActualPrimitiveTopologicalPulledFunnel
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.ActualPrimitiveTopologicalPulledFunnel
open GeneralMultibrot.ActualPrimitiveTopologicalCoverFibers
namespace GeneralMultibrot.ActualPrimitivePulledPhaseGeometry
set_option maxHeartbeats 4200000

theorem actual_pulled_phase_geometry {K K₀ X Y V:Set ℂ}{M:Filter ℂ}
    {P Q P' F T R J θ:ℂ→ℂ}{h k:ℝ}{m:ℕ}(hm:0<m)
    (hK:IsCompact K)(hKn:K.Nonempty)(hX:IsOpen X)(hXK:X⊆Kᶜ)
    (A:UniversalEnd X (𝓝ˢ K) θ Q k)(B:AF Y M P h)
    (hNear:∃O∈𝓝ˢ K,O\K⊆X)
    (hLocal:∀u∈X,∃O:Set ℂ,IsOpen O∧u∈O∧InjOn F O)
    (Tc:ContinuousOn T (S k))(Rc:ContinuousOn R (S h))
    (Tm:MapsTo T (S k) (S h))(Rm:MapsTo R (S h) (S k))
    (hRT:∀z∈S k,R (T z)=z)(hTR:∀z∈S h,T (R z)=z)
    (hComm:∀z∈S k,P (T z)=F (Q z))
    (Tper:∀z∈S k,∀n:ℤ,T (z+n)=T z+((m:ℤ)*n:ℤ))
    (Rper:∀z∈S h,∀n:ℤ,R (z+((m:ℤ)*n:ℤ))=R z+n)
    (Tlow:∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(T z).im<ε)
    (Rlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(R z).im<ε)
    (hPFib:∀z∈S (h/2),∀w∈S (h/2),P z=P w→∃n:ℤ,w=z+n)
    {s a t:ℝ}(hs:0<s)(hsh:s<h/2)(ht:0<t)(htk:t<k)
    (hVeq:V=K₀∪P '' S s)
    (hVfr:frontier V=(fun v:ℝ=>P ((v:ℂ)+(s:ℂ)*I)) '' Icc 0 1)
    (hFK:MapsTo F K K₀)
    (hJ:∀z∈S k,P' (J z)=Q z)
    (hJlo:∀z∈S h,z.im≤s→J (R z)∈S a)
    (hTlo:∀z∈S t,(T z).im<s):
    let C:=fun z:ℂ=>Q (R ((m:ℂ)*z))
    let U:=K∪C '' S (s/(m:ℝ))
    TauCeti.IsJordanDomain U∧K⊆U∧MapsTo F U V∧MapsTo F (frontier U) (frontier V)∧
      closure U⊆K∪P' '' S a∧K∪Q '' S t⊆U∧
      (∀z∈S t,∀w∈S t,Q z=Q w→∃n:ℤ,w=z+n):=by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  let C:ℂ→ℂ:=fun z=>Q (R ((m:ℂ)*z))
  let U:=K∪C '' S (s/(m:ℝ))
  obtain ⟨hUJ,hUFr,hCcomm,hCX⟩:=actual_topological_pulled_funnel hm hK hKn hX hXK A B hNear
    hLocal Tc Rc Tm Rm hRT hTR hComm Tper Rper Tlow Rlow hPFib hs hsh
  have hsH:s/(m:ℝ)<h/(m:ℝ):=div_lt_div_of_pos_right (hsh.trans (half_lt_self B.h_pos)) hmR
  have hSc:∀z∈S (h/(m:ℝ)),(m:ℂ)*z∈S h:=by
    intro z hz
    change 0<((m:ℂ)*z).im∧((m:ℂ)*z).im<h
    rw[show ((m:ℂ)*z).im=(m:ℝ)*z.im by simp[mul_im]]
    exact ⟨mul_pos hmR hz.1,by simpa[mul_comm] using (lt_div_iff₀ hmR).1 hz.2⟩
  have hSbounds:∀z∈S (h/(m:ℝ)),z.im≤s/(m:ℝ)→((m:ℂ)*z).im≤s:=by
    intro z hz he
    rw[show ((m:ℂ)*z).im=(m:ℝ)*z.im by simp[mul_im]]
    simpa[mul_comm] using (le_div_iff₀ hmR).1 he
  have hSub:∀z∈S (h/(m:ℝ)),z.im≤s/(m:ℝ)→C z∈P' ''S a:=by
    intro z hz he
    exact ⟨J (R ((m:ℂ)*z)),hJlo _ (hSc z hz) (hSbounds z hz he),hJ _ (Rm (hSc z hz))⟩
  have hFU:MapsTo F U V:=by
    intro z hz
    rw[hVeq]
    rcases hz with hz|⟨w,hw,rfl⟩
    · exact Or.inl (hFK hz)
    · have hwH:w∈S (h/(m:ℝ)):=⟨hw.1,hw.2.trans hsH⟩
      rw[hCcomm w hwH]
      refine Or.inr (mem_image_of_mem _ ?_)
      change 0<((m:ℂ)*w).im∧((m:ℂ)*w).im<s
      rw[show ((m:ℂ)*w).im=(m:ℝ)*w.im by simp[mul_im]]
      exact ⟨mul_pos hmR hw.1,by simpa[mul_comm] using (lt_div_iff₀ hmR).1 hw.2⟩
  have hCircle:∀v:ℝ,P ((v:ℂ)+(s:ℂ)*I)∈frontier V:=by
    intro v
    let n:ℤ:=⌊v⌋
    let u:ℝ:=v-(n:ℝ)
    have hu:u∈Icc (0:ℝ) 1:=⟨Int.fract_nonneg v,(Int.fract_lt_one v).le⟩
    have hU:(u:ℂ)+(s:ℂ)*I∈S h:=by simp[S,hs,hsh.trans (half_lt_self B.h_pos)]
    rw[hVfr]
    refine ⟨u,hu,?_⟩
    have he:(v:ℂ)+(s:ℂ)*I=((u:ℂ)+(s:ℂ)*I)+(n:ℂ):=by dsimp[u];push_cast;ring
    rw[he,B.per hU]
  have hFr:MapsTo F (frontier U) (frontier V):=by
    intro z hz
    rw[hUFr] at hz
    obtain ⟨v,hv,rfl⟩:=hz
    let w:ℂ:=(v:ℂ)+(s/(m:ℝ):ℝ)*I
    have hw:w∈S (h/(m:ℝ)):=by simp[w,S,div_pos hs hmR,hsH]
    change F (C w)∈frontier V
    rw[hCcomm w hw]
    have he:(m:ℂ)*w=(((m:ℝ)*v:ℝ):ℂ)+(s:ℂ)*I:=by
      dsimp[w];push_cast;field_simp <;> ring
    rw[he]
    exact hCircle _
  have hInner:U⊆K∪P' ''S a:=by
    intro z hz
    rcases hz with hz|⟨w,hw,rfl⟩
    · exact Or.inl hz
    · exact Or.inr (hSub w ⟨hw.1,hw.2.trans hsH⟩ hw.2.le)
  have hFrSub:frontier U⊆K∪P' ''S a:=by
    intro z hz
    rw[hUFr] at hz
    obtain ⟨v,hv,rfl⟩:=hz
    let w:ℂ:=(v:ℂ)+(s/(m:ℝ):ℝ)*I
    have hw:w∈S (h/(m:ℝ)):=by simp[w,S,div_pos hs hmR,hsH]
    exact Or.inr (hSub w hw (by simp[w]))
  have hCl:closure U⊆K∪P' ''S a:=by
    intro z hz
    by_cases hzU:z∈U
    · exact hInner hzU
    · exact hFrSub (hUJ.isOpen.frontier_eq.symm▸⟨hz,hzU⟩)
  have hTsmall:∀z∈S t,T z∈S s:=fun z hz=>⟨(Tm ⟨hz.1,hz.2.trans htk⟩).1,hTlo z hz⟩
  have hSource:K∪Q ''S t⊆U:=by
    rintro z (hz|⟨w,hw,rfl⟩)
    · exact Or.inl hz
    · let u:=T w/(m:ℂ)
      have hu:u∈S (s/(m:ℝ)):=by
        change 0<u.im∧u.im<s/(m:ℝ)
        rw[show u.im=(T w).im/(m:ℝ) by simp[u,Complex.div_ofReal_im]]
        exact ⟨div_pos (hTsmall w hw).1 hmR,div_lt_div_of_pos_right (hTsmall w hw).2 hmR⟩
      refine Or.inr ⟨u,hu,?_⟩
      change Q (R ((m:ℂ)*u))=Q w
      rw[show (m:ℂ)*u=T w by dsimp[u];field_simp,hRT _ ⟨hw.1,hw.2.trans htk⟩]
  have hFib:∀z∈S t,∀w∈S t,Q z=Q w→∃n:ℤ,w=z+n:=by
    intro z hz w hw he
    exact actual_topological_cover_half_fibers A.af B hLocal Tc Rc Tm Rm hRT hTR hComm Tper Tlow Rlow hPFib
      ⟨hz.1,hz.2.trans htk⟩ ⟨hw.1,hw.2.trans htk⟩
      ⟨(hTsmall z hz).1,(hTsmall z hz).2.trans hsh⟩
      ⟨(hTsmall w hw).1,(hTsmall w hw).2.trans hsh⟩ he
  exact ⟨hUJ,subset_union_left,hFU,hFr,hCl,hSource,hFib⟩

end GeneralMultibrot.ActualPrimitivePulledPhaseGeometry
