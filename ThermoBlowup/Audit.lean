/-
# Axiom audit

Every headline result below depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). In particular no `sorry` and no custom `axiom` is
used anywhere: Brouwer's no-retraction theorem and the paper's analytic results enter
`theoremA_of_framework` as explicit *hypotheses* (`NoRetraction 4` and `PaperResults`), not as
axioms.
-/
import ThermoBlowup

open ThermoBlowup

-- the main theorem, assuming Brouwer and the paper's intermediate results
#print axioms theoremA_of_framework
-- consequences of the formal statement of Theorem A
#print axioms sharpness_of_theoremA
#print axioms vanishing_rate_of_theoremA
-- the topological selection argument (Steps 3–4 of `rc9:main`)
#print axioms ShootingData.exists_trapped
#print axioms outgoing_of_sq_deriv
-- the maximum principle and the fuel bound
#print axioms min_principle
#print axioms IsClassicalSolution.fuel_bound
#print axioms IsClassicalSolution.temp_nonneg
-- maximality and gluing
#print axioms isMaximal_of_tendsto_atTop
#print axioms IsClassicalSolution.of_forall_lt
-- the chart lemma `fimiv7:chart`
#print axioms chart_speed_identity
#print axioms chart_speed_bounds
#print axioms chart_Kbeta
#print axioms chart_clock_identity
#print axioms ChartTrajectory.tendsto_beta
#print axioms ChartTrajectory.tendsto_tau
-- Proposition `check:criticalchart`
#print axioms critical_chart_beta_bounded
-- Part I facts
#print axioms htail_comparison
#print axioms htail_far_burning
#print axioms rpow_inv_sub_tendsto_zero
#print axioms key_ineq
#print axioms theta_dd_le
#print axioms theta_second_deriv
#print axioms Cplus_integrand_le
#print axioms Cplus_bound
#print axioms wronskian_identity
#print axioms hasDerivAt_wronskian
#print axioms htail_flux_algebra
-- parameters and Remark `rc9:meaning`
#print axioms hypotheses_A_to_main
#print axioms exp_pow_le_e_mul_exp_rpow
#print axioms exists_nu_near_one_integer_in_window
-- ODE comparison principles (Part IV, "Four elementary tools")
#print axioms ode_min_principle
#print axioms ode_min_principle_neumann
#print axioms interval_comparison
#print axioms interval_comparison_neumann
#print axioms halfline_comparison
-- Part IV lemmas: `coldcomp` (a), (b), `hotmax`, `hotmaxeps`, `uc8:strip` (b), `fuelid`,
-- the convexity step of `hotstripv5:absorption`, and `rc9:riccati` (a)
#print axioms coldcomp_a
#print axioms coldcomp_a_deriv
#print axioms coldcomp_b
#print axioms hotmax
#print axioms hotmaxeps
#print axioms strip_decay
#print axioms fuelid
#print axioms absorption_convexity
#print axioms riccati_le
-- Part I lemmas `outv4:rankone` and `fuelcommonv4:poincare`
#print axioms rank_one_inversion
#print axioms constrained_poincare
-- Corollary `evo:terminal`: the closing asymptotic computation
#print axioms tendsto_log_one_div_sq
#print axioms terminal_power_step
#print axioms terminal_expansion
#print axioms terminal_root
#print axioms terminal_asymptotics
-- Proposition `ct20:intervals`: Neumann problems on large intervals
#print axioms reflect_C2
#print axioms IsNeumannSolution.pde_F_Icc
#print axioms coupled_comparison
#print axioms neumann_stability
#print axioms neumann_intervals
#print axioms intervals_of_theoremA
-- Brouwer's no-retraction theorem, and Theorem A from `PaperResults` alone
#print axioms no_smooth_retraction
#print axioms exists_smooth_sphere_map
#print axioms noRetraction
#print axioms ShootingData.exists_trapped'
#print axioms theoremA_of_paperResults
-- Lemmas `uc8:strip` (a) and `rc9:apriori`
#print axioms strip_deriv_bound_cG
#print axioms apriori_growth
-- The Gaussian Poincaré inequality and Lemma `fuelcommonv4:poincare` for functions
#print axioms gauss_poincare_interval
#print axioms gauss_poincare_half_interval
#print axioms gauss_poincare_halfline
#print axioms constrained_gauss_poincare

-- Lemma `htail:asymptotics`
#print axioms htail_asymptotics
-- Lemma `depthobsv4:scalar`
#print axioms kappaRho_lt_exp
#print axioms exp_neg_one_lt_half
#print axioms lawRem_nonneg
#print axioms lawRem_chord
#print axioms depthobs_scalar
#print axioms depthobs_scalar_eventually
-- Lemma `rc9:riccati` (b), (c)
#print axioms riccati_lower
#print axioms riccati_trap
#print axioms riccati_large
-- Section `foundationv3:inner`: the scalar inner profile
#print axioms innerTheta_zero
#print axioms range_innerTheta
#print axioms innerTheta_strictAnti
#print axioms contDiff_innerTheta
#print axioms hasDerivAt_innerTheta
#print axioms hasDerivAt_innerTheta_deriv
#print axioms innerTheta_dd_bounds
#print axioms innerTheta_asymp_atTop
#print axioms Cplus_lt_two
#print axioms innerTheta_asymp_atBot
#print axioms integral_innerQ_theta
#print axioms integral_eta_innerQ_theta
-- Lemma `directv4:lem:fund`: the inner fundamental system
#print axioms fund_wronskian
#print axioms hasDerivAt_fundY1'
#print axioms hasDerivAt_fundY2'
#print axioms inner_fundamental_system
-- Lemma `coldv3:firstzero` (all parts except smooth dependence on `σ`)
#print axioms ColdSol.cold_flux
#print axioms ColdSol.cold_first_zero
#print axioms ColdSol.cold_signs
#print axioms ColdSol.cold_integrals
#print axioms ColdSol.cold_unique
#print axioms ColdSol.cold_sturm
#print axioms ColdSol.cold_b_two
#print axioms ColdSol.cold_b_ge_one
#print axioms ColdSol.cold_b_lower
#print axioms ColdSol.cold_variation
-- Lemmas `directv4:lem:sigma` and `directv4:lem:flux`
#print axioms sigma_equation
#print axioms sigma_equation_eta
#print axioms flux_F1
#print axioms flux_F2
-- Lemma `coldv3:firstzero`: dependence on `σ` and the formula `coldv3:shape`
#print axioms ColdSol.diff_le
#print axioms ColdFamily.continuousAt_firstZero
#print axioms ColdFamily.firstZero_bijOn
#print axioms ColdFamily.hasDerivAt_firstZero
#print axioms ColdFamily.hasDerivAt_sigmaOf
#print axioms ColdFamily.shape_log
-- Lemma `coldv3:asymptotics`
#print axioms Jinf_sub_gaussF_le
#print axioms tail_mills
#print axioms dawD_expansion
#print axioms ColdSol.H_bounds
#print axioms ColdSol.gaussF_sub_flux_le
#print axioms ColdFamily.cold_asymptotics
#print axioms ColdSol.var_remainder_le
#print axioms ColdSol.var_mass
#print axioms ColdFamily.hasDerivAt_k
#print axioms ColdFamily.cold_log_k_deriv
-- Corollary `coldv3:matching`
#print axioms Pstar_eq
#print axioms hasDerivAt_Pstar
#print axioms Pstar_asymp
#print axioms ColdFamily.matching_derivatives
#print axioms ColdFamily.matching_root
-- Global existence for linear ODEs, and the cold solutions without existence hypotheses
#print axioms LinCoeff.exists_global
#print axioms exists_secondOrder
#print axioms exists_coldFamily
#print axioms ColdFamily.exists_varFamily
#print axioms ColdFamily.cold_log_k_deriv'
#print axioms ColdFamily.matching_derivatives'
#print axioms ColdFamily.matching_root'
-- Theorem `coldregv3:theorem`, Steps 3 and 5
#print axioms fuel_comparison
#print axioms edge_ivp
#print axioms kummer_edge
#print axioms e3_bound
-- Theorem `coldregv3:theorem`: the contraction (Step 3), the kernels (Step 2), the regime,
-- the edge errors and the centroid
#print axioms ColdData.fuel_bounds
#print axioms ColdData.fuel_diff
#print axioms ColdData.cold_bvp
#print axioms concave_ratio
#print axioms Wd_ge_quarter
#print axioms kernel_local
#print axioms ColdData.of_inputs
#print axioms ColdFamily.coldData_regime
#print axioms ColdFamily.cold_region_bvp
#print axioms ColdFamily.cold_region_bvp_matching
#print axioms ColdFamily.kummer_edge_regime
#print axioms ColdData.centroid_bound
#print axioms ColdFamily.cold_region_edge
-- Lemma `hotv3:construction`: backward integrals, the fuel Riccati map (Step 2), the
-- temperature contraction (Step 3), existence and uniqueness (abstract form)
#print axioms BackKernel.abs_back_le
#print axioms BackKernel.hasDerivAt_back
#print axioms BackKernel.back_unique
#print axioms backKernel_gauss
#print axioms HotTempData.fuel_riccati
#print axioms HotTempData.fuel_ode
#print axioms HotTempData.fuel_unique
#print axioms HotTempData.fuel_power
#print axioms HotData.tempData
#print axioms HotData.fuel_env
#print axioms HotData.rho_sub_le
#print axioms HotData.r_sub_le
#print axioms HotData.hot_bvp
-- Lemma `hotv3:construction` in the paper's regime: Mills bounds, the inner-profile tail,
-- the hot data, existence/uniqueness/bounds and the edge outputs
#print axioms innerTheta_le_exp
#print axioms hasDerivAt_vA
#print axioms vA_ge
#print axioms vA_le
#print axioms Wfree_bounds
#print axioms hotA_bounds
#print axioms hotq_bounds
#print axioms hotData_regime
#print axioms hot_region_bvp
#print axioms ColdFamily.hot_region_bvp_matching
-- Global existence for globally Lipschitz ODEs (gluing Picard-Lindelöf steps)
#print axioms LipField.exists_global
#print axioms LipField.unique_symm
-- Lemma `zonev3:nonlinear`: truncation, bootstrap, energy, phase, cold edge, uniqueness
#print axioms bootstrap_backward
#print axioms zoneField_lipField
#print axioms hasDerivAt_zoneE
#print axioms f_mul_abs_fd_le
#print axioms ZoneHyp.EZ_le
#print axioms ZoneHyp.estimates
#print axioms ZoneHyp.truncated_exists
#print axioms ZoneHyp.bootstrap
#print axioms ZoneHyp.unique
#print axioms innerC0_bounds
#print axioms phase_deriv_le
#print axioms zone_edge_value
#print axioms zone_edge_slope
#print axioms zone_nonlinear
-- Lemma `matchv3:closure`: exact differences, error bounds, injectivity, contraction, zero
#print axioms abs_mul_log_sub_sub_le
#print axioms MatchHyp.Gt_eq
#print axioms MatchHyp.E_C0
#print axioms MatchHyp.E_lip
#print axioms MatchHyp.injective_bound
#print axioms MatchHyp.Tm_contract
#print axioms MatchHyp.exists_zero
#print axioms MatchHyp.zero_estimates
#print axioms MatchHyp.matching_closure
#print axioms MatchHyp.jacobian_bound
#print axioms lipschitz_of_fderiv_le
-- Lemma `matchv3:parameter-C1`: branch of zeros, derivative of the matching map, velocities
#print axioms branch_of_strictFDeriv
#print axioms MatchHyp.lead_derivs
#print axioms MatchHyp.deriv_errs
#print axioms MatchHyp.velocity
#print axioms MatchHyp.zero_interior
#print axioms MatchHyp.parameter_C1
#print axioms MatchHyp.a_dot_bounds
#print axioms MatchHyp.coefficient_velocity
-- Lemma `thresholdv4:lemma`: integrals, threshold equation, `u₋`, kernel, Green formula, spectrum
#print axioms integral_V_absD
#print axioms integral_V_theta_absD
#print axioms integral_V_absD_sq
#print axioms eVec_normalized
#print axioms uVec_normalized
#print axioms inner_eVec_uVec
#print axioms inner_vVec_eVec
#print axioms threshold_eigen_ode
#print axioms theta_solves
#print axioms thJ_bounds
#print axioms uMinus_solves
#print axioms uMinus_wronskian
#print axioms uMinus_bounds
#print axioms uMinus'_nonneg
#print axioms tendsto_uMinus_atBot
#print axioms uMinus_le_exp
#print axioms R0_le_rho
#print axioms R0_le
#print axioms integral_theta_source_Ioi
#print axioms integral_uMinus_source_Iic
#print axioms green_absD
#print axioms S0_eVec
#print axioms schur_quadratic_le
#print axioms schur_quadratic_abs_le
#print axioms S0_quadratic_le
#print axioms S0_quadratic_eVec
#print axioms schur_operator_le
#print axioms schur_operator_bochner
#print axioms S0_norm_le
#print axioms S0_norm_eVec
#print axioms S0_nonneg
#print axioms S0_nonneg_prod
#print axioms integral_V_theta_sq_absD
#print axioms integrable_thV_rho
#print axioms S0_hilbertSchmidt
#print axioms schur_eigen_simple
#print axioms S0_eigen_simple
-- Lemma `allpairv4:separation`: time gap and absorption along slowly varying paths
#print axioms pstar_ratio
#print axioms exp_half_le_pstar
#print axioms time_gap
#print axioms absorption
-- Lemma `fuelcommonv4:core`: the cold core fixes the constraint constant
#print axioms integral_gauss_Ioi
#print axioms constraintConst_smul
#print axioms constraintConst_eq
#print axioms tendsto_gauss_moment
#print axioms tendsto_ratio
#print axioms target_eq
#print axioms target_le
#print axioms core_constraint_rescaled
#print axioms core_constraint
-- Scalar ingredients of Theorem `innercountv4:theorem`
#print axioms reaction_bound
#print axioms ground_state_identity
#print axioms scalar_form_nonneg
#print axioms zero_energy_not_L2
-- Theorem `fuelcommonv4:resolvent`: coercivity and the a priori resolvent bound
#print axioms fuel_coercive
#print axioms fuel_imag_le
#print axioms sector_geometry
#print axioms resolvent_lower_bound
#print axioms fuel_resolvent_abstract
#print axioms fuel_form_identity
#print axioms fuel_coercive_test
-- Lemma `mixedsourcev4:cuts`: ordered logarithmic cutoffs and strip inclusion
#print axioms log_cutoffs
-- Corollary `outv4:scale`: the transition coefficient
#print axioms transition_identity
#print axioms delta_formula
#print axioms ctr_formula
#print axioms ctr_scaling
#print axioms ctr_small
#print axioms ctr_large
#print axioms ctr_three_halves
#print axioms gaussian_transfer_tail
#print axioms gaussian_transfer
#print axioms depth_multiplier
#print axioms reserve_transfer
#print axioms reserve_embedding
#print axioms physical_reserve_norm
#print axioms physical_reserve
#print axioms physical_reserve_delta
#print axioms window_gauss_bound
#print axioms hot_gaussian_norms
#print axioms prepared_transfer
#print axioms prepared_transfer_of_prepared
#print axioms unnormalized_bound
#print axioms strip_value_transfer
#print axioms pstar_mono
#print axioms pstar_ratio_symm
#print axioms pstar_asymp
#print axioms profile_ratio_four
#print axioms reactCoeff_lower
#print axioms reserve_obstruction
#print axioms hot_forcing_sign
#print axioms reaction_mass
#print axioms reaction_mass_norm
#print axioms ode_min_principle_strict
#print axioms interval_comparison_strict
#print axioms relative_fuel_bound
#print axioms observation_upgrade
#print axioms observation_upgrade_norm
#print axioms multiplier_norm_bound
#print axioms kernel_moment_transfer
#print axioms gauss_ibp_halfline
#print axioms energy_identity_one
#print axioms energy_identity_sq
#print axioms pair_cs
#print axioms energy_estimate_one
#print axioms energy_estimate_sq
#print axioms cosh_barrier_comparison
#print axioms fastloc_cold
#print axioms fastloc_cold_exp
#print axioms layer_flux_bounds
#print axioms layer_fuel_growth
#print axioms layer_fuel_growth_f
#print axioms amp_cold_fuel
#print axioms amp_cold_fuel_f
#print axioms crossing_exponent_le
#print axioms crossing_reaction
#print axioms crossing_reaction_bounded
#print axioms dilation_bound_scalar
#print axioms energy_Dbound
#print axioms V1_lower
#print axioms gaussian_barrier_margin
#print axioms fuelhot_bound
#print axioms fuelhot_sigma
#print axioms hot_sigma_bound
#print axioms hot_sigma_interval
#print axioms gauss_tail_first_moment
#print axioms gauss_tail_le
#print axioms gauss_tail_linear
#print axioms slope_from_flux
#print axioms psiv_hot_far
#print axioms psiv_hot_near
#print axioms hot_K_bound
#print axioms variation_bound
#print axioms integral_exp_decay_le
#print axioms psiv_hot_int
#print axioms gw_shift
#print axioms xlow_bound
#print axioms xlow_from_slope
#print axioms coop_contra
#print axioms coop_comparison
#print axioms tail_MB1
#print axioms tail_MB2
#print axioms tail_MG1
#print axioms tail_MG2
#print axioms tail_growth_values
#print axioms linear_vs_sqrt
#print axioms tail_flux_limit
-- Lemma `directv4:lem:strip`: Steps 3–5 (decay, endpoint, variation of parameters) and closing
#print axioms abs_sub_le_of_abs_deriv_le
#print axioms fundY1'_le_half
#print axioms one_add_abs_sq_mul_exp_le
#print axioms fundY1'_weighted
#print axioms gamma_one_hasDerivAt
#print axioms gamma_two_hasDerivAt
#print axioms gamma_recover
#print axioms gamma_recover_deriv
#print axioms hasDerivAt_expShift
#print axioms hasDerivAt_expShiftNeg
#print axioms strip_assemble
#print axioms strip_variation
#print axioms strip_hot_decay
#print axioms deriv_bound_unit
#print axioms deriv_bound_two
#print axioms strip_endpoint
#print axioms strip_endpoint_combined
#print axioms strip_sigma_bound
#print axioms strip_close
-- Lemma `directv4:lem:alpha`: `∫Vϑ' = -½`, the three parts of (G2), the absorption
#print axioms continuous_fundY1
#print axioms continuous_fundY1'
#print axioms abs_fundY1_le_one
#print axioms hasDerivAt_half_sq_fundY1
#print axioms integral_V_dtheta
#print axioms one_add_mul_exp_neg_le
#print axioms strip_V_dtheta
#print axioms strip_change_of_variables
#print axioms strip_weight_integral
#print axioms gw_strip_variation
#print axioms alpha_strip_part
#print axioms alpha_cold_side
#print axioms alpha_hot_near
#print axioms alpha_hot_far
#print axioms alpha_split
#print axioms alpha_absorb
#print axioms alpha_bound
#print axioms alpha_psiv_moment
-- Lemma `directv4:lem:adj`: conjugation identity, integration by parts, the adjoint system
#print axioms gw_zero
#print axioms adj_h_mnu
#print axioms adj_conj
#print axioms hasDerivAt_adjH
#print axioms hasDerivAt_adjH'
#print axioms adj_conj_hasDerivAt
#print axioms hasDerivAt_adj_flux
#print axioms adj_flux_eq
#print axioms hasDerivAt_adj_vflux
#print axioms adj_weak_identity
#print axioms test_fn_facts
#print axioms test_fn_zero_at_zero
#print axioms adj_test_identity
#print axioms adjoint_system
-- Lemma `directv4:lem:cold`: the Volterra operator, the explicit supersolution, the majorant
#print axioms expSq_mul_gw
#print axioms gw_le_one'
#print axioms gw_le_gw
#print axioms expSq_le_expSq
#print axioms hasDerivAt_coldInner
#print axioms continuous_coldIntegrand
#print axioms hasDerivAt_coldK
#print axioms continuous_coldK
#print axioms coldK_zero
#print axioms coldK_of_ode
#print axioms coldK_const_mul
#print axioms coldK_sub
#print axioms coldK_mono
#print axioms coldK_congr
#print axioms coldK_nonneg
#print axioms coldK_le
#print axioms abs_coldK_le
#print axioms volterra_nonpos
#print axioms coldK_volterra
#print axioms hasDerivAt_coldI
#print axioms continuous_coldI
#print axioms coldI_zero
#print axioms coldI_bounds
#print axioms hasDerivAt_coldK_one
#print axioms hasDerivAt_coldKp
#print axioms coldK_one_ode
#print axioms one_sub_mul_exp_le
#print axioms coldK_one_tderiv
#print axioms coldI_scale
#print axioms coldK_one_scale
#print axioms cold_supersolution
#print axioms cold_row_volterra
#print axioms cold_forcing_bound
#print axioms cold_row_majorant
#print axioms cold_row_majorant_e
#print axioms coldK_one_mono
#print axioms cold_centre_close
#print axioms cold_centre_value
#print axioms cold_row_bound
-- Theorem `directv4:thm:B` (a)–(c) and Corollary `directv4:cor:239`
#print axioms sigma_sq_le
#print axioms sq_le_three_mul
#print axioms thmB_cold_piece
#print axioms thmB_strip_piece
#print axioms rpow_le_rpow_one
#print axioms rpow_nonneg_of_one_le
#print axioms thmB_a
#print axioms thmB_b_Sv
#print axioms thmB_b
#print axioms thmB_c_Sv
#print axioms thmB_c
#print axioms cor239
-- `fimiv7:initial`, `uc8:outgoing`, the eigenvector algebra of `fimiv7:spectral`
#print axioms scale_comparison
#print axioms outgoing_logderiv
#print axioms outgoing_barrier
#print axioms augGen_eigen
#print axioms augGen_left
#print axioms augGen_left_zero
#print axioms augGen_neg_P
#print axioms augGen_W_coord
#print axioms augGen_pairing
-- Row calculus: `uc8:centralODE`, parts of `fimiv7:unstableODE` and `fimiv7:projected`
#print axioms row_hasDerivAt
#print axioms row_ode
#print axioms row_dot_column
#print axioms row_eigen_deriv
#print axioms row_derivative_formula
#print axioms idempotent_family_deriv
#print axioms idempotent_deriv_algebra
-- `fimiv7:rawX`, `rc9:relfour`
#print axioms raw_scale
#print axioms relfour_bound
#print axioms relfour_cold
-- `centralspacev4:pinpair`
#print axioms pinpair_identity
#print axioms pinpair_bound
#print axioms pinpair_asymptotic
-- `fimiv7:rawvector`, `fimiv7:phase`, `fimiv7:defect`, `fimiv7:lambda2`
#print axioms rawvector_correction
#print axioms rawvector_modal
#print axioms rawvector_modal_hasDerivAt
#print axioms phase_sigma
#print axioms phase_bs
#print axioms phase_hs
#print axioms phase_bound
#print axioms defect_frozen
#print axioms defect_ambient
#print axioms lambda2_column
#print axioms lambda2_k_limit
-- `uc8:trick`, `fimiv7:representation`, `fimiv7:residues`, `fimiv7:reduced`
#print axioms frozenB
#print axioms frozenB_eigen_iff
#print axioms trick_resolvent
#print axioms trick_column
#print axioms trick_semigroup
#print axioms voc_backward
#print axioms vandermonde_two
#print axioms vandermonde_bound
#print axioms residues_det
#print axioms residues_fast
#print axioms residues_combine
#print axioms reduced_max
#print axioms reduced_residue
-- `ampoverlapv4:positive`
#print axioms amp_normalization
#print axioms amp_coefficient_pos
#print axioms amp_overlap_limit
#print axioms amp_eigenvalue_limit
#print axioms amp_eigenvalue_pos
-- `uc8:weak`, `uc8:amp`
#print axioms moving_barrier
#print axioms weak_trap
#print axioms amp_bracket
#print axioms amp_outgoing
-- `uc8:Sj`
#print axioms resolvent_comm_proj
#print axioms artificial_resolvent
#print axioms artificial_reduced
#print axioms artificial_reduced_limit
-- `fimiv7:pair`, `ct17:causal`, `uc8:E3frame`, `rc9:initialstate`
#print axioms pair_response
#print axioms pair_direct
#print axioms pair_moment_integral
#print axioms pair_cost
#print axioms impulse_filter
#print axioms impulse_field
#print axioms causal_A8_eigen
#print axioms causal_A8_pin
#print axioms causal_A8_integral
#print axioms family_identity_deriv
#print axioms E3_LdotFa
#print axioms E3_Y_equation
#print axioms E3_decomposition
#print axioms initialstate_W
-- `hotfuelv5:material`, `fimiv7:cutprepared`
#print axioms k_rho_bound
#print axioms k_rho_lt
#print axioms material_decay
#print axioms material_barrier_log
#print axioms material_brace
#print axioms exp_second_deriv
#print axioms material_operator
#print axioms material_super
#print axioms burn_exponent
-- `filteredprepv6:compatibility`, `fimiv7:allpairinterface`
#print axioms compat_gram
#print axioms compat_rows
#print axioms compat_delta
#print axioms compat_b_bound
#print axioms compat_filter
#print axioms allpair_A_bounds
#print axioms allpair_split
-- `hotfuelv5:initial`, `hotfuelgradv5:initial`
#print axioms k_rho_pred_ge
#print axioms initial_numerator_neg
#print axioms ratio_antitone
#print axioms initial_fuel_bound
#print axioms cutoff_fuel_deriv
#print axioms initial_cutoff_gradient
-- `pinmodesv4:gram`, `pinmodesv4:sigma`
#print axioms gram_pairing
#print axioms gram_inverse
#print axioms gram_inverse'
#print axioms gram_delta_bounds
#print axioms gram_inv_hasDerivAt
#print axioms sigma_hasDerivAt
#print axioms sigma_norm_bound
-- `fimiv7:projected`, `fimiv7:unstableODE`, `uc8:centralODE`
#print axioms biorth_deriv
#print axioms projected_raw
#print axioms projected_identity
#print axioms projected_R_deriv
#print axioms row_artificial
#print axioms filter_eq_W
#print axioms projected_divided
#print axioms projected_kbar
#print axioms artificial_on_range
#print axioms zeta_ode
#print axioms rowderivative_family
#print axioms split_identity
#print axioms centralODE_full
#print axioms centralODE_bounds
-- `fimiv7:spectral`
#print axioms triangular_bijective
#print axioms artificial_bijective
#print axioms artificial_pole
#print axioms artificial_restrict
#print axioms rows_annihilate
#print axioms unstable_projection
#print axioms unstable_projection_kills
#print axioms frozen_conjugation
#print axioms frozenB_left
#print axioms frozenB_biorth
#print axioms frozenB_neg_P
#print axioms frozenB_artificial
#print axioms frozen_kprime
-- `fimiv7:representation`, `fimiv7:split`, `ct17:causal`
#print axioms strong_product_rule
#print axioms strong_continuousWithinAt
#print axioms voc_semigroup
#print axioms semigroup_eigen
#print axioms voc_stable
#print axioms representation_full
#print axioms causal_le_full
#print axioms impulse_semigroup
#print axioms causal_A8_formula
-- `fimiv7:allpairinterface`, `uc8:E3frame`, `fimiv7:cutprepared`, `rc9:initialstate`
#print axioms logderiv_sum_bound
#print axioms allpair_logderiv
#print axioms E3_DY
#print axioms E3_drift
#print axioms E3_reaction
#print axioms E3_Fa
#print axioms E3_mu
#print axioms E3_total
#print axioms cut_annulus_weight
#print axioms cut_power_small
#print axioms cut_far_weight
#print axioms cutprepared_assembly
#print axioms initialstate_W_norm
#print axioms initialstate_k_bound
#print axioms initialstate_c_bound
-- `uc8:rawobs`, `uc8:exactODE`, `uc8:kappa`, `uc8:forcing`
#print axioms rawobs_identities
#print axioms rawobs_norm
#print axioms pin_projection_deriv
#print axioms exactODE_pin_pairings
#print axioms exactODE_frame
#print axioms exactODE_fast
#print axioms exactODE_Hnat
#print axioms exactODE_column_norm
#print axioms kappa_bound
#print axioms budget_bound
#print axioms polylog_negpow_tendsto
#print axioms forcing_bound
#print axioms forcing_theta_tendsto
-- `rc9:tubeimplies`, `rc9:fast`, `uc8:hY`, `uc8:Fanorm`
#print axioms abs_log_one_add_le_tube
#print axioms tube_b_bound
#print axioms tube_h_bound
#print axioms tube_V_bound
#print axioms tube_dhG
#print axioms fast_remainder
#print axioms hY_bound
#print axioms Fanorm_bound
-- `centralgraphv4:rows`, `ampdiagv4:weaknumerator`, `pinmodesv4:b`
#print axioms row_projection_deriv
#print axioms row_formula
#print axioms gaussian_density_deriv
#print axioms eigenvalue_deriv
#print axioms weaknumerator_bound
#print axioms bmode_deriv
#print axioms bmode_bound
-- `ampdiagv4:column`, `ampdiagv4:cold`, `ampdiagv4:theorem`, `pinmodesv4:F0`
#print axioms column_decomp
#print axioms column_eigen_deriv
#print axioms column_d
#print axioms column_W
#print axioms column_d_bound
#print axioms column_c
#print axioms column_bound
#print axioms normalization_deriv
#print axioms cold_param_equation
#print axioms cold_param_volterra
#print axioms coldK_expSq
#print axioms coldK_weighted
#print axioms coldK_L1
#print axioms coldK_L2
#print axioms cold_weighted_absorb
#print axioms diag_cold_pairing
#print axioms diag_connection
#print axioms F0_strip
#print axioms F0_hot_pointwise
#print axioms F0_norm
-- `centralgraphv4:free`, `centralgraphv4:adjoint`, `centralgraphv4:left`, `centralgraphv4:projections`
#print axioms oscillator_ibp
#print axioms oscillator_identity
#print axioms oscillator_cs
#print axioms osc_cross
#print axioms osc_xv
#print axioms osc_ratio
#print axioms osc_ratio_bk
#print axioms osc_relative
#print axioms osc_moments
#print axioms conj_derivs
#print axioms conj_identity
#print axioms neumann_symmetric
#print axioms drift_adjoint_ibp
#print axioms oscillator_adjoint
#print axioms dilation_conj
#print axioms free_graph
#print axioms adjoint_rhs_bound
#print axioms Ef_hot_pointwise
#print axioms far_tail_pointwise
#print axioms left_action_bound
#print axioms idem_deriv_relation
#print axioms idem_corner
#print axioms idem_blocks
#print axioms block_reduced_right
#print axioms block_reduced_left
#print axioms block_offdiag
#print axioms block_offdiag'
#print axioms projection_four_blocks
#print axioms projection_deriv_bound
#print axioms offdiag_block_bound
-- `pinmodesv4:ordinary`, `pinmodesv4:theorem`, `ampparamv4:*`, `centralspacev4:dilationnorm`, `centralspacev4:ampdrift`
#print axioms cauchy_inner_bound
#print axioms ordinary_reconstruction
#print axioms pin_local_derivative
#print axioms pin_c_deriv
#print axioms pin_c_bound
#print axioms reaction_hot_u
#print axioms reaction_hot_v
#print axioms reaction_cold
#print axioms relative_xv_bound
#print axioms ring_inverse_hasDerivAt
#print axioms resolvent_param_deriv
#print axioms neumann_bound
#print axioms perturbed_factor
#print axioms perturbed_inverse_bound
#print axioms amp_numerator_bound
#print axioms core_row_deriv
#print axioms rescale_connection
#print axioms one_connection_bound
#print axioms two_region_norm
#print axioms ampdrift_bound
-- `weakgaugev4:theorem`, `pinparamv4:row`, `driftsourcev4:fuel`, `driftsourcev4:theorem`
#print axioms proj_column_relation
#print axioms weak_column_deriv
#print axioms gauss_density_sq_deriv
#print axioms weak_gamma
#print axioms gauss_moment_ibp
#print axioms weak_moment_bound
#print axioms weak_bounds
#print axioms zeta_param_deriv
#print axioms pin_kernel_deriv
#print axioms pin_normalized_deriv
#print axioms reaction_scale_deriv
#print axioms inner_temp_interior
#print axioms pin_local_row
#print axioms cold_transpose
#print axioms cold_factor_bound
#print axioms w0_operator
#print axioms w0_supersolution
#print axioms wG_supersolution
#print axioms exp_tail_integral
#print axioms column_mass_bound
#print axioms cold_output_mass
#print axioms drift_reconstruction
#print axioms pin_reduced_row
-- `geompairv4:variation`, `geompairv4:theorem`, `geomprepv4:theorem`, `centralpinv4:theorem`
#print axioms fuel_second_dilation
#print axioms temp_second_dilation
#print axioms gauss_flux
#print axioms hot_second_dilation
#print axioms geom_DG_bound
#print axioms Fa_dot_identity
#print axioms Fa_dot_bound
#print axioms mills_ratio
#print axioms backward_flux
#print axioms three_region_norm
#print axioms sum_cancel
#print axioms green_solvability
#print axioms reduction_of_order
#print axioms dstar_bound
-- `centralspacev4:local`, `centralspacev4:hot`, `centralspacev4:variation`, `ampv4:family`, `ampv4:theorem`, `ampadjv4:theorem`, `ampoverlapv4:lemma`
#print axioms sqrt_weight_deriv
#print axioms cold_square_integral
#print axioms point_source_form
#print axioms pocket_rows_bound
#print axioms ft_operator_identity
#print axioms quarter_power_derivs
#print axioms ft_lower_bound
#print axioms gauss_super_coeff
#print axioms pochhammer_neg
#print axioms pochhammer_pos
#print axioms monotone_variation
#print axioms temp_flux_chain
#print axioms dilation_commutator
#print axioms family_G_equation
#print axioms amp_reconstruction
#print axioms amp_eigen_scale
#print axioms adjoint_decomposition_bound
#print axioms gaussian_core_integral
#print axioms overlap_weight_bound
-- `outerrowsv4:*`, `outerdiagv4:*`
#print axioms gauss_barrier_identity
#print axioms exists_le_interval_integral
#print axioms endpoint_ratio_tendsto
#print axioms rank_one_norm
#print axioms rank_one_row_bound
#print axioms outer_row_complement
#print axioms outer_graph_chain
#print axioms outer_inverse_chain
#print axioms two_exp_supersolution
#print axioms sobolev_sup_chain
#print axioms outer_W_identity
#print axioms outer_gamma
#print axioms outer_column_bound
#print axioms outer_row_decomp
#print axioms rank_one_proj_deriv
-- `driftkernelv4:multiplier`, `driftkernelv4:theorem`, `driftkernelv4:commutator`
#print axioms resolvent_hasDerivAt_complex
#print axioms resolvent_pow_hasDerivAt
#print axioms multiplier_hasDerivAt
#print axioms graph_low_chain
#print axioms graph_high_chain
#print axioms geometric_band_sum
#print axioms commutator_bound
#print axioms commutator_bound_weighted
-- `ordinarykernelv4:*`, `pairmeasurev4:lemma`, `v3:dyadic-lemma`, `v3:regularizer`, `frozenallv4:kernel`
#print axioms half_line_sobolev
#print axioms band_ratio
#print axioms pow_exp_le_factorial
#print axioms moment_weight_le
#print axioms field_prep_chain
#print axioms causal_filter_deriv
#print axioms gamma_moment
#print axioms band_profile_sup
#print axioms band_profile_integral
#print axioms band_pointwise
#print axioms regularizer_pointwise
#print axioms regularizer_counterexample
-- `mixedreactv4:*`, `mixedsourcev4:Mkernel`
#print axioms V_ratio_bounds
#print axioms scale_ratio_numeric
#print axioms half_ratio_chain
#print axioms reaction_ftc
#print axioms depth_lower_bound
#print axioms remote_reaction_tail
#print axioms oriented_integral_bound
#print axioms Mkernel_chain
-- `depthobsv4:filtered`, `allpairv4:theorem`, `allpairv4:unnormalized`, `modalpairv4:theorem`
#print axioms amplitude_ratio
#print axioms log_deriv_rescale
#print axioms separated_pair_decay
#print axioms gaussian_moment_monotone
#print axioms pinned_column_X2
#print axioms endpoint_velocity
#print axioms modal_near_sum
-- `hottempgradv5:localheat`, `hotfuelgradv5:local`, `hottempgradv5:forcing`, `hotflatv5:comparison`
#print axioms affine_characteristic
#print axioms characteristic_transform
#print axioms characteristic_size
#print axioms half_gaussian_moment
#print axioms heat_derivative_L1
#print axioms fuel_gradient_chain
#print axioms log_growth_bound
#print axioms monotone_of_log_deriv_nonneg
#print axioms barrier_heat_identity
#print axioms barrier_dominates
-- `hotfuelgradv5:cylinders`, `hotfuelgradv5:theorem`, `hottempgradv5:cutoff`, `hottempv5:reserve`
#print axioms cylinder_drift_bounds
#print axioms cylinder_scale_ratio
#print axioms log_oscillation
#print axioms rescaled_gradient
#print axioms compensated_identity
#print axioms dilation_product
#print axioms reserve_power
#print axioms temperature_ratio_bound
-- `hotstripv5:comparison`, `hotstripv5:smalltrace`, `hotstripv5:referenceinitial`
#print axioms cut_velocity
#print axioms edge_barrier_residual
#print axioms transient_residual
#print axioms residual_absorb
#print axioms interior_barrier_small
#print axioms prepared_monotone
#print axioms reference_initial_ratio
-- `hotfuelv5:profile`, `hotfuelv5:theorem`
#print axioms gaussian_tail_power
#print axioms Tq_hasDerivAt
#print axioms Phi_le_one
#print axioms log_reaction_deriv
#print axioms outer_coefficient_positive
#print axioms drop_absorption
-- `hotflatv5:reference`, `hotflatv5:theorem`, `hottempv5:theorem`
#print axioms transition_symm
#print axioms transition_integral
#print axioms flatten_value
#print axioms flatten_deriv
#print axioms fraction_limit_chain
#print axioms free_thermal_ode
#print axioms free_thermal_lower
#print axioms plus_residual
#print axioms plus_residual_lower
-- `hottempv5:initialdata`, `hottempgradv5:theorem`, `hotfuelgradv5:prepared`
#print axioms cutoff_perturbation_nonpos
#print axioms cutoff_cap
#print axioms exp_quarter_dominates
#print axioms far_radius_bounds
#print axioms far_gradient_chain
#print axioms outer_end_ratio
#print axioms absorption_cap
#print axioms prepared_tail_chain
-- `coldtrajv5:raw`, `coldtrajv5:scalarcut`, `coldgradv5:strip`
#print axioms reaction_exponent_identity
#print axioms fuel_cap_chain
#print axioms scalar_cut_chain
#print axioms rpow_second_order
#print axioms QB_bound
-- `coldtrajv5:depth`, `coldgradv5:theorem`, `coldgradv5:physical`
#print axioms depthBarrier_hasDerivAt
#print axioms depthBarrier_deriv2
#print axioms depthBarrier_source
#print axioms depthBarrier_zero
#print axioms depthBarrier_nonneg
#print axioms gradient_equation
#print axioms weighted_coefficient
#print axioms volterra_weighted_sup
-- `reactbridgev5:near`, `reactbridgev5:convolution`, `rawprepv5:theorem`
#print axioms lipschitz_of_deriv_bound
#print axioms time_exponential
#print axioms exp_factor_absorb
#print axioms strip_norm_chain
#print axioms strip_natural_chain
#print axioms prepared_norm_assembly
-- `filteredprepv6:*`
#print axioms pinned_equation
#print axioms pinned_value_chain
#print axioms integrate_weighted_derivative
#print axioms modal_budget
#print axioms filtered_dilation_identity
#print axioms filtered_scaling
#print axioms transfer_norm_chain
-- `cutresv6:identity`, `cutresv6:small`, `trajsourcev6:theorem`, `trajsourcev6:difference`
#print axioms cutoff_transport
#print axioms cutoff_commutator
#print axioms Fa_coefficient
#print axioms interpolated_temperature
#print axioms annulus_smallness
#print axioms amplitude_transfer
#print axioms difference_sum_chain
-- `fimiv7:pinderivative`, `fimiv7:identification`, `fimiv7:P32`, `uc8:laplace`
#print axioms pin_quotient_deriv
#print axioms pin_quotient_bound
#print axioms frozen_fourier_solution
#print axioms P32_chain
#print axioms hermite_relative_coeff
#print axioms laplace_exponential
#print axioms laplace_exponential_neg
-- `fimiv7:burningdensity`, `fimiv7:Farow`, `fimiv7:interior`
#print axioms burning_decomposition
#print axioms exp_sub_one_le_mul_exp
#print axioms abs_exp_sub_one_le_mul_exp
#print axioms abs_exp_sub_one_sub_le
#print axioms exp_sub_one_bounds
#print axioms QB_nonneg
#print axioms QB_hasDerivAt
#print axioms rpow_sub_rpow_le_mul
#print axioms coarse_fuel_chain
#print axioms strip_weight_chain
#print axioms gaussian_flux_tail
#print axioms Fa_source_identity
#print axioms Fa_resolvent
#print axioms Fa_partial_fractions
#print axioms Fa_W_moment
#print axioms Fa_kprime_moment
#print axioms A5_cancellation
#print axioms C2_difference
#print axioms delta_moment_chain
#print axioms interior_sum
#print axioms theta_tendsto_zero
-- `uc8:pinned`, `uc8:fast`, `uc8:weakrow`
#print axioms Dtilde_equation
#print axioms half_absorb
#print axioms cold_power_absorb
#print axioms pinned_hot_system
#print axioms linear_gaussian_tail
#print axioms augmented_k_lower
#print axioms rj_chain
#print axioms fast_energy_chain
#print axioms gaussian_weight_param_deriv
#print axioms gamma_fast_formula
#print axioms gamma_fast_bound
#print axioms strip_change_of_variables_eta
#print axioms fast_k_bounds
#print axioms volterra_kernel_bound
#print axioms strip_value_chain
#print axioms weakrow_hot_absorb
#print axioms pu_from_pv
-- `uc8:pairings`, `uc8:fastcol`, `ct17:transfer`
#print axioms row_Fa_pairing
#print axioms row_Fa_bound
#print axioms weak_cold_chain
#print axioms square_gap
#print axioms gaussian_exterior_ratio
#print axioms profile_pairing_power
#print axioms interval_osc_bound
#print axioms interval_sobolev
#print axioms landau_interpolation
#print axioms fast_supersolution_decay
#print axioms fast_supersolution_growth
#print axioms fast_hot_system
#print axioms weight_ratio_bound
#print axioms exp_to_power
#print axioms cut_inclusion
#print axioms sqrt_E_ratio
#print axioms strip_inclusion
#print axioms quarter_power_ratio
-- `uc8:initial`, `uc8:ambient`, `uc8:familylemma`
#print axioms eigen_semigroup
#print axioms tail_exponential_moment
#print axioms t_exp_absorb
#print axioms pair_part_chain
#print axioms A8_identity
#print axioms A8_j
#print axioms unstable_part_chain
#print axioms ambient_closure_Y
#print axioms ambient_closure_X
#print axioms pinned_ell_zero
#print axioms family_decomposition
#print axioms ck_difference
#print axioms row_select
#print axioms tail_power_absorb
-- `rc9:Qfree`, `rc9:frames`, `rc9:negl`, `rc9:admissible`
#print axioms eps_weight_limit
#print axioms limit_zero_of_sq_integrable
#print axioms flux_vanishes
#print axioms flux_formula
#print axioms edge_flux_bound
#print axioms layer_ratio_chain
#print axioms gaussian_power_identity
#print axioms gaussian_monotone_param
#print axioms pin_support_transfer
#print axioms dilation_derivative_identity
#print axioms four_quarters
#print axioms fuel_positivity_margin
#print axioms temperature_positivity
#print axioms layer_decay_one
-- `rc9:closure`, `rc9:reg`, `rc9:chart`, `rc9:cont`, `evo:terminal`
#print axioms barrier_power_link
#print axioms initial_barriers
#print axioms barrier_sandwich
#print axioms log_parameter_ftc
#print axioms resolvent_perturbation
#print axioms dhG_formula
#print axioms cutoff_h_derivative
#print axioms reflection_extension
#print axioms gaussian_norm_continuous
#print axioms source_budget
#print axioms terminal_kappa_bound
#print axioms terminal_rpow_expansion
-- `hottempgradv5:initialdata`, `highv4:coefficients`, `highv4:inverse`, `highv4:filtered`
#print axioms initial_Dv0
#print axioms initial_Dv0_bound
#print axioms far_lipschitz_margin
#print axioms pin_bound
#print axioms sqrt_coefficient_bound
#print axioms middle_weight_chain
#print axioms form_real_part
#print axioms imag_form_bound
#print axioms rotated_coercivity
#print axioms coercive_resolvent_chain
#print axioms gn_exponent
#print axioms high_sector_multipliers
#print axioms filtered_output_chain
#print axioms prepared_filter_exponent
#print axioms burning_filter_exponent
-- `greenV4:scalar`, `greenV4:bracket`, `greenV4:tails`, `innercountv4:analytic`
#print axioms strip_elementary
#print axioms rpow_three_quarters_sq
#print axioms bracket_chain
#print axioms physical_kernel_factor
#print axioms inner_kernel_identity
#print axioms omitted_pointwise
#print axioms tail_product_identity
#print axioms hs_tail_chain
#print axioms volterra_kernel_limit
#print axioms volterra_kernel_ode
#print axioms volterra_conjugation
-- `outv4:theorem`, `transv4:theorem`, `transv4:derivatives`
#print axioms vplus_alt
#print axioms Delta_identity
#print axioms perturb_bounds
#print axioms cout_ratio_bounds
#print axioms fourth_power_comparison
#print axioms nearby_invertible
#print axioms poly_exp_decay
#print axioms transition_cauchy
#print axioms disc_comparable
-- `lowv4:kernels`, `lowv4:outer`, `lowv4:theorem`, `lowv4:coupled-spectrum`
#print axioms second_resolvent
#print axioms annulus_point_chain
#print axioms annulus_form_chain
#print axioms cout_leading
#print axioms variation_of_constants_bound
#print axioms frame_quadratic_roots
#print axioms frame_roots_simple
#print axioms coupled_reconstruction
#print axioms coupled_eigenvector_nonzero
-- `centralv4:pole-count`, `centralv4:two`, `fixedlowv4:localized`, `fixedlowv4:resolvent`
#print axioms jacobson_inverse
#print axioms quadratic_near_one
#print axioms central_disc_numeric
#print axioms cout_in_disc
#print axioms disc_excludes_zero
#print axioms K_factorization
#print axioms gaussian_conj_derivative
#print axioms gaussian_conj_square
#print axioms gaussian_flux_derivative
#print axioms column_row_cancel
#print axioms riesz_projection_bound
-- `pocketv4:kernels`, `pocketv4:outer`, `pocketv4:reduction`, `pocketv4:two`
#print axioms sobolev_point_from_derivative
#print axioms rank_one_point
#print axioms pole_split_bound
#print axioms re_pos_of_near_one
#print axioms pocket_root
#print axioms cout_nonzero_of_near
#print axioms quotient_derivative_bound
#print axioms stable_eigenvalue_negative
#print axioms amp_eigenvalue_scale
#print axioms distinct_by_separation
-- `centralprojv4:*`, `largeinterv4:cold`, `largeinterv4:lower`
#print axioms local_green_chain
#print axioms frame_double_pole
#print axioms K_pole_split
#print axioms projection_circle_chain
#print axioms exp_chord_bound
#print axioms cold_error_chain
#print axioms kappa_lower_bound
-- `interresv4:theorem`, `innerfinitev4:*`
#print axioms interres_chain
#print axioms interres_polynomial
#print axioms kappa_window
#print axioms c_infty_pos
#print axioms exterior_hs_bound
-- `fasttransferv4:*`, `frozenallv4:five`, `frozenallv4:strip`, `directv4:actual`
#print axioms fast_ordinary_chain
#print axioms fast_ordinary_scale
#print axioms fast_circle_positive
#print axioms fast_projection_chain
#print axioms amp_eigenvalue_positive
#print axioms fast_eigenvalue_positive
#print axioms cauchy_strip_chain
#print axioms inv_le_rpow_three_quarters
#print axioms resolvent_power_norms
#print axioms rpow_power_identity
#print axioms flux_nonpos_of_deriv
#print axioms cold_E_small
-- `burnlowv4:*`, `prelowv4:theorem`
#print axioms hot_reaction_tail
#print axioms reaction_mass_chain
#print axioms frame_ibp
#print axioms burning_source_v0
#print axioms local_weight_bound
-- `agmonv4:*`, `interframev4:*`
#print axioms agmon_absorb
#print axioms gaussian_factor_compact
#print axioms agmon_absorb_gaussian
#print axioms agmon_row_chain
#print axioms reaction_absorb_high
#print axioms weighted_kernel_pointwise
#print axioms exp_dominates_sqrt
#print axioms prepared_tail_absorb
-- `nativesectorv4:*`, `sectorcoupledv4:*`
#print axioms robin_size
#print axioms b0_identity
#print axioms common_weight_ratio
#print axioms root_size_lower
#print axioms omitted_mass_chain
-- `burninterv4:*`, `burntransitionv4:*`, `burncompactv4:rows`
#print axioms burning_energy_chain
#print axioms filter_derivatives
#print axioms filter_power_bound
#print axioms robin_ibp
#print axioms shifted_norm_lower
#print axioms central_subtraction_small
#print axioms thin_strip_distance
-- `preinterv4:*`
#print axioms reaction_mass_identity
#print axioms sqrt_r_v0_chain
#print axioms sqrt_split_chain
#print axioms large_R_chain
#print axioms cauchy_radius_half
-- `upperbridgev4:*`, `filteredkernelv4:theorem`
#print axioms normalized_scalar_scales
#print axioms cone_im_lower
#print axioms cone_disc_inclusion
#print axioms kernel_moment_identity
-- `weakdriftv4:*`, `artificialv4:*`
#print axioms volterra_flux_form
#print axioms weak_pairing_chain
#print axioms impulse_k_ode
#print axioms impulse_W_identity
#print axioms regularized_exponential
#print axioms rate_change_k
#print axioms rate_change_v
#print axioms artificial_resolvent_split
-- `centralenvv4:*`, `ambientkernelv4:theorem`
#print axioms diff_eigen_equation
#print axioms hot_power_supersolution
#print axioms dilation_compact_bound
#print axioms prepared_three_terms
#print axioms tail_weight_absorb
#print axioms field_component_chain
-- `hotregv4:Frechet`, `zonev3:C1`, `inputv3:all-premises`, `cutv3:*`, `assemblev3:theorem`
#print axioms taylor_remainder_lipschitz
#print axioms Phi_hot_le_one
#print axioms backward_value_chain
#print axioms terminal_taylor_bound
#print axioms cold_normalization
#print axioms cold_slope_identity
#print axioms hot_riccati_root
#print axioms va_flux_equation
#print axioms log_beta_derivative
#print axioms explicit_beta_chain
#print axioms elasticity_lipschitz
#print axioms strictMono_of_elasticity
#print axioms P_definition
#print axioms eta_coordinate
-- `momv4:theorem`, `extcutv4:*`, `fuelv4:theorem`, `framev4:lemma`
#print axioms ratio_to_difference
#print axioms sqrt_tail_sum
#print axioms sqrt_ratio_bound
#print axioms log_derivative_difference
#print axioms ideal_first_integral
#print axioms cold_exponential_tail
#print axioms hot_exponential_tail
#print axioms rank_one_idempotent
#print axioms no_pole_gap
#print axioms regular_part_distance
#print axioms frame_multiplier_identity
#print axioms hermite_diag_bound
-- ParabolicComparison.lean: parabolic comparison principles
#print axioms ThermoBlowup.cmp_core
#print axioms ThermoBlowup.comparison_region
#print axioms ThermoBlowup.comparison_halfline
#print axioms ThermoBlowup.comparison_interval
#print axioms ThermoBlowup.comparison_line
#print axioms ThermoBlowup.semilinear_comparison_halfline
#print axioms ThermoBlowup.semilinear_comparison_interval
#print axioms ThermoBlowup.expPow_lipschitz
#print axioms ThermoBlowup.temperature_comparison_halfline
#print axioms ThermoBlowup.temperature_lower_comparison_halfline
#print axioms ThermoBlowup.fuel_comparison_halfline
-- HeatKernel.lean: the heat kernel
#print axioms ThermoBlowup.integral_heatKernel
#print axioms ThermoBlowup.heatKernel_hasDerivAt_x
#print axioms ThermoBlowup.heatKernel_hasDerivAt_xx
#print axioms ThermoBlowup.heatKernel_hasDerivAt_t
#print axioms ThermoBlowup.heatKernel_heat_equation
#print axioms ThermoBlowup.integral_abs_heatKernel_x
#print axioms ThermoBlowup.heatKernel_le_gaussBound
#print axioms ThermoBlowup.integral_gaussBound
#print axioms ThermoBlowup.abs_heatConv_le
#print axioms ThermoBlowup.tendsto_heatConv
-- Duhamel.lean: the Duhamel representation
#print axioms ThermoBlowup.cutoffR_deriv_bounds
#print axioms ThermoBlowup.integral_mul_deriv2_eq
#print axioms ThermoBlowup.locPair_hasDerivAt_raw
#print axioms ThermoBlowup.locPair_deriv_eq
#print axioms ThermoBlowup.locPairDeriv_bound
#print axioms ThermoBlowup.locPair_identity
#print axioms ThermoBlowup.heat_pair_identity
#print axioms ThermoBlowup.tendsto_backward_heatConv
#print axioms ThermoBlowup.duhamel_representation
-- ThermoDuhamel.lean: Duhamel formulas, free-evolution bounds, uniqueness
#print axioms ThermoBlowup.IsClassicalSolution.temperature_duhamel_from
#print axioms ThermoBlowup.IsClassicalSolution.fuel_duhamel_from
#print axioms ThermoBlowup.IsClassicalSolution.temperature_duhamel
#print axioms ThermoBlowup.IsClassicalSolution.fuel_duhamel
#print axioms ThermoBlowup.IsClassicalSolution.fuel_le_free_heat
#print axioms ThermoBlowup.IsClassicalSolution.temp_ge_free_heat
#print axioms ThermoBlowup.DuhamelHyp.sub
#print axioms ThermoBlowup.unique_step
#print axioms ThermoBlowup.IsClassicalSolution.unique
-- HeatSemigroup.lean: derivatives of the heat semigroup
#print axioms ThermoBlowup.hasDerivAt_heatSG_x
#print axioms ThermoBlowup.abs_heatSGx_le
#print axioms ThermoBlowup.hasDerivAt_heatSG_of_deriv
#print axioms ThermoBlowup.hasDerivAt_heatSGx_x
#print axioms ThermoBlowup.hasDerivAt_heatSG_time
#print axioms ThermoBlowup.hasDerivAt_heatSG_time_C1
#print axioms ThermoBlowup.tendsto_heatConv_gen
#print axioms ThermoBlowup.tendsto_heatSG_zero
#print axioms ThermoBlowup.continuousAt_heatConv_param
#print axioms ThermoBlowup.continuousAt_heatConvX_param
-- DuhamelOp.lean: the Duhamel operator
#print axioms ThermoBlowup.hasDerivAt_duhOp_x
#print axioms ThermoBlowup.abs_duhOp_le
#print axioms ThermoBlowup.abs_duhOpX_le
#print axioms ThermoBlowup.hasDerivAt_duhOpX_x
#print axioms ThermoBlowup.duhOpX_continuous
#print axioms ThermoBlowup.duhOp_continuous
#print axioms ThermoBlowup.duhOp_hasDerivWithinAt
#print axioms ThermoBlowup.duhOp_hasDerivAt_time
#print axioms ThermoBlowup.freeEvol_continuous
#print axioms ThermoBlowup.freeEvol_hasDerivAt_t
#print axioms ThermoBlowup.duhOp_sub
-- LocalExistence.lean, LocalClassical.lean: local existence of classical solutions
#print axioms ThermoBlowup.mild_solution_exists
#print axioms ThermoBlowup.MildSol.isClassical
#print axioms ThermoBlowup.local_classical_exists
-- ClassicalOps.lean, Maximal.lean: maximal classical solutions and the blowup alternative
#print axioms ThermoBlowup.IsClassicalSolution.mono
#print axioms ThermoBlowup.IsClassicalSolution.shift
#print axioms ThermoBlowup.IsClassicalSolution.congr
#print axioms ThermoBlowup.IsClassicalSolution.glue
#print axioms ThermoBlowup.GoodSol.extend
#print axioms ThermoBlowup.exists_maximal_solution
#print axioms ThermoBlowup.IsClassicalSolution.maximal_of_unbounded
#print axioms ThermoBlowup.global_or_maximal
-- NeumannExist.lean: existence for the Neumann problem and its blowup alternative
#print axioms ThermoBlowup.IsClassicalSolution.reflect
#print axioms ThermoBlowup.C1Data.fold
#print axioms ThermoBlowup.IsClassicalSolution.neumann
#print axioms ThermoBlowup.neumann_exists
#print axioms ThermoBlowup.neumann_family
#print axioms ThermoBlowup.neumann_intervals_exist
#print axioms ThermoBlowup.intervals_of_theoremA_exist
-- Stability.lean, StabilityDeriv.lean: Lemma `rc9:physical` (continuous dependence on the data)
#print axioms ThermoBlowup.IsMaxSol
#print axioms ThermoBlowup.exists_maxSol
#print axioms ThermoBlowup.DuhamelHyp.bound_of_data
#print axioms ThermoBlowup.stab_step
#print axioms ThermoBlowup.stability_const
#print axioms ThermoBlowup.IsMaxSol.lsc
#print axioms ThermoBlowup.maxSol_param
#print axioms ThermoBlowup.physical_flow
#print axioms ThermoBlowup.DuhamelHyp.hasDerivAt_x
#print axioms ThermoBlowup.DuhamelHyp.abs_dSpace_le
#print axioms ThermoBlowup.stability_dSpace
#print axioms ThermoBlowup.DuhamelHyp.dSpace2_eq
#print axioms ThermoBlowup.stability_dSpace2
#print axioms ThermoBlowup.maxSol_param_deriv
-- RegularizerL1.lean, DirectSlopeEta.lean: `v3:regularizer` (integrated estimate), `directv4:lem:psiv-hot` (inner variable)
#print axioms ThermoBlowup.regularizer_L1
#print axioms ThermoBlowup.reaction_integral_eta
#print axioms ThermoBlowup.psiv_hot_near_eta
-- EdgeLayerShape.lean: Lemma `rc9:layer` (shape facts and part (c))
#print axioms ThermoBlowup.layer_shape
#print axioms ThermoBlowup.innerTheta_neg_ge
#print axioms ThermoBlowup.layer_fuel_edge
#print axioms ThermoBlowup.layer_fuel_cold
#print axioms ThermoBlowup.thermalV_ge
#print axioms ThermoBlowup.layer_depth
-- AmpRemainder.lean: Proposition `rc9:amp`, the remaining assertions
#print axioms ThermoBlowup.amp_strip
#print axioms ThermoBlowup.amp_hot
#print axioms ThermoBlowup.amp_cold_grad
#print axioms ThermoBlowup.amp_cold_grad_origin
#print axioms ThermoBlowup.amp_cold_temp
-- HotFuelReaction.lean: Corollary `hotfuelv5:reaction`, the first two assertions
#print axioms ThermoBlowup.hot_fuel_reaction
-- FastLocDeriv.lean: Lemma `rc9:fastloc`, cold-side derivatives (weighted interpolation)
#print axioms ThermoBlowup.landau_interval
#print axioms ThermoBlowup.weighted_interpolation
#print axioms ThermoBlowup.fastloc_cold_deriv
-- FastLocHot.lean: Lemma `rc9:fastloc`, the hot side
#print axioms ThermoBlowup.hotBarrier_super
#print axioms ThermoBlowup.hot_comparison
#print axioms ThermoBlowup.fastloc_hot_values
#print axioms ThermoBlowup.integral_exp_shift_Ioi
#print axioms ThermoBlowup.gmL_le_shift
#print axioms ThermoBlowup.flux_deriv_bound
-- ODEParam.lean: differentiable dependence of ODE solutions on a parameter or on the initial value
#print axioms ThermoBlowup.fderiv_remainder_uniform
#print axioms ThermoBlowup.ode_param_lipschitz
#print axioms ThermoBlowup.ode_param_hasDerivAt
#print axioms ThermoBlowup.ode_param_deriv
#print axioms ThermoBlowup.ode_initial_hasDerivAt
#print axioms ThermoBlowup.exists_linear_sol
#print axioms ThermoBlowup.ode_initial_deriv
#print axioms ThermoBlowup.ode_initial_deriv_back
-- ZoneDeriv.lean, ZoneC1Tools.lean, ZoneC1.lean: Lemma `zonev3:C1`
#print axioms ThermoBlowup.zone_param_deriv
#print axioms ThermoBlowup.ZoneHyp.mem_zBox
#print axioms ThermoBlowup.weighted_backward
#print axioms ThermoBlowup.backward_linear_bound
#print axioms ThermoBlowup.c1_absorb
#print axioms ThermoBlowup.ZoneHyp.c1_pointwise
#print axioms ThermoBlowup.ZoneHyp.c1_core
#print axioms ThermoBlowup.ZoneHyp.c1_core_mu
#print axioms ThermoBlowup.zone_C1
#print axioms ThermoBlowup.zone_C1_mu
-- ODEParam.lean: uniform version
#print axioms ThermoBlowup.ode_initial_uniform
-- ColdEdgeDeriv.lean: Theorem `coldregv3:theorem`, Step 5, parameter derivatives of the edge problem
#print axioms ThermoBlowup.forced_edge_bound
#print axioms ThermoBlowup.edge_param_deriv
#print axioms ThermoBlowup.edge_deriv_bounds
#print axioms ThermoBlowup.hasDerivAt_moving
#print axioms ThermoBlowup.edge_errors_deriv
-- ColdEdgeDeriv.lean: the edge error `e₃⁰` (`W'(ξ) = 2aξJ(aξ²)`)
#print axioms ThermoBlowup.hasDerivAt_jPow
#print axioms ThermoBlowup.jRatio_bounds
#print axioms ThermoBlowup.hasDerivAt_jRatio
#print axioms ThermoBlowup.Wd_eq_jPow
#print axioms ThermoBlowup.Pstar_eq_jPow
#print axioms ThermoBlowup.hasDerivAt_Pstar_jPow
#print axioms ThermoBlowup.e3_log_deriv
#print axioms ThermoBlowup.e3_regime
-- ODEParam: Fréchet dependence on a vector parameter through the initial value
#print axioms ThermoBlowup.ode_initial_fderiv_uniform
#print axioms ThermoBlowup.ode_initial_fderiv
-- UnifDeriv: uniform differentiability, implicit functions, solutions near a solution
#print axioms ThermoBlowup.UDeriv.integral₂
#print axioms ThermoBlowup.UDeriv.integral_exp₂
#print axioms ThermoBlowup.UDeriv.integral_outer
#print axioms ThermoBlowup.UDeriv.continuousOn
#print axioms ThermoBlowup.UDeriv.of_fderiv_uniform
#print axioms ThermoBlowup.hasDerivAt_implicit
#print axioms ThermoBlowup.ode_exists_near
#print axioms ThermoBlowup.ode_family_near
-- ColdKParam: coldregv3:Kparameter
#print axioms ThermoBlowup.ColdFamily.hasDerivAt_K_curve
#print axioms ThermoBlowup.ColdSol.concave_lower
#print axioms ThermoBlowup.ColdSol.var_flux_ge
#print axioms ThermoBlowup.ColdFamily.kparam_scalar
#print axioms ThermoBlowup.ColdFamily.kparam_curve
-- ColdPB / ColdC1Bounds: coldregv3 Step 4
#print axioms ThermoBlowup.PBSol.wronskian
#print axioms ThermoBlowup.PBSol.psi_eq
#print axioms ThermoBlowup.PBSol.chi_eq
#print axioms ThermoBlowup.PBSol.temp_eq
#print axioms ThermoBlowup.PBSol.phi_eq
#print axioms ThermoBlowup.pbD_eq_depth
#print axioms ThermoBlowup.depth_scale
#print axioms ThermoBlowup.hasDerivAt_depth_param
#print axioms ThermoBlowup.depthC_bounds
#print axioms ThermoBlowup.dpsi_bound
#print axioms ThermoBlowup.dphi_bound
#print axioms ThermoBlowup.bootstrap2
#print axioms ThermoBlowup.PBHyp.psi
#print axioms ThermoBlowup.PBHyp.chi
#print axioms ThermoBlowup.PBHyp.phi
#print axioms ThermoBlowup.PBHyp.dphi_eq
#print axioms ThermoBlowup.PBHyp.step4
-- UnifDeriv tools: one-sided to two-sided derivatives, reflection, extension of solutions
#print axioms ThermoBlowup.hasDerivAt_of_hasDerivWithinAt_Ici
#print axioms ThermoBlowup.hasDerivAt_reflect
#print axioms ThermoBlowup.ode_extend_right
-- ColdShoot: the cold system as a parameter-augmented IVP
#print axioms ThermoBlowup.hasFDerivAt_coldAug
#print axioms ThermoBlowup.coldAug_refl
#print axioms ThermoBlowup.pbSol_of_aug
#print axioms ThermoBlowup.aug_of_phys
#print axioms ThermoBlowup.phys_of_aug
#print axioms ThermoBlowup.ColdClass.unique
#print axioms ThermoBlowup.ode_dist_le
#print axioms ThermoBlowup.ident_of_aug
#print axioms ThermoBlowup.kummer_block_eq
#print axioms ThermoBlowup.pbD_lip
#print axioms ThermoBlowup.ode_family_frechet
-- ColdFamilyC1: C¹ dependence of the cold class solutions
#print axioms ThermoBlowup.omega_deriv_pos
#print axioms ThermoBlowup.cold_family_PBHyp
-- ColdRegimeC1: the Step 4 estimates in the paper's regime
#print axioms ThermoBlowup.ColdData.of_inputsH
#print axioms ThermoBlowup.ColdFamily.coldDataH_regimeZ
#print axioms ThermoBlowup.pb_kernels
#print axioms ThermoBlowup.ColdClass.regime_bounds
#print axioms ThermoBlowup.hasDerivAt_ellZ
#print axioms ThermoBlowup.step4_T_le
#print axioms ThermoBlowup.PBHyp.step4_edge
#print axioms ThermoBlowup.innerI_pb
#print axioms ThermoBlowup.ColdFamily.cold_corrections_curve
-- ColdEdgeC1: the edge errors and the centroid with derivatives in the regime
#print axioms ThermoBlowup.ColdFamily.edge_ivp_regime
#print axioms ThermoBlowup.edge_coef_bounds
#print axioms ThermoBlowup.ColdFamily.muK_bounds
#print axioms ThermoBlowup.ColdFamily.xi_ell_facts
#print axioms ThermoBlowup.ColdFamily.kummer_edge_deriv_curve
#print axioms ThermoBlowup.ColdClass.temp_eq
#print axioms ThermoBlowup.e3_deriv_curve
#print axioms ThermoBlowup.ColdFamily.cold_edge_curve
#print axioms ThermoBlowup.centroid_int_bound
#print axioms ThermoBlowup.ColdFamily.cold_centroid_curve
-- ColdRegionC1: Theorem coldregv3:theorem, the parameter derivatives in the paper's form
#print axioms ThermoBlowup.ColdFamily.muK_pos
#print axioms ThermoBlowup.ColdFamily.mu_curve
#print axioms ThermoBlowup.ColdFamily.exists_class_curve
#print axioms ThermoBlowup.ColdFamily.cold_region_C1
-- Lemma hotv3:construction, Step 4 (free temperature)
#print axioms ThermoBlowup.vA_eq_phi
#print axioms ThermoBlowup.Wfree_eq_hotG
#print axioms ThermoBlowup.abs_hotPhiD_le
#print axioms ThermoBlowup.ud_freeW
#print axioms ThermoBlowup.ud_freeV
#print axioms ThermoBlowup.abs_freeWD_le
#print axioms ThermoBlowup.abs_hotRD_le
#print axioms ThermoBlowup.abs_hotAD_le
#print axioms ThermoBlowup.abs_hotwpD_le
-- Lemma hotv3:construction, Step 5 (abstract estimates)
#print axioms ThermoBlowup.bdd_sol_le'
#print axioms ThermoBlowup.absorb
#print axioms ThermoBlowup.abs_exp_sub_one_sub_le_max
#print axioms ThermoBlowup.HotTwo.lip
#print axioms ThermoBlowup.HotTwo.rem
#print axioms ThermoBlowup.exists_bdd_sol_Ici
#print axioms ThermoBlowup.hot_cand_exists
-- Lemma hotv3:construction, Steps 4-5 in the regime
#print axioms ThermoBlowup.hot_y_system
#print axioms ThermoBlowup.hotTwo_of_sys
#print axioms ThermoBlowup.HotReg.facts
#print axioms ThermoBlowup.rhoR_bounds_abs
#print axioms ThermoBlowup.hot_y_bounds
#print axioms ThermoBlowup.hot_pair_bounds
#print axioms ThermoBlowup.hot_cand_bounds
#print axioms ThermoBlowup.hot_step
#print axioms ThermoBlowup.hot_region_C1
-- Lemma hotv3:construction, Step 6 (the Riccati correction)
#print axioms ThermoBlowup.hasDerivAt_hotGD_y
#print axioms ThermoBlowup.abs_hotGDy_le
#print axioms ThermoBlowup.sigma_scalar
#print axioms ThermoBlowup.sigma_dot_bound
#print axioms ThermoBlowup.HotReg.small_Zb
#print axioms ThermoBlowup.hasDerivAt_integral_of_wUDeriv
#print axioms ThermoBlowup.hot_region_sigma
-- Lemma hotv3:construction, Step 7 (edge outputs and centroid)
#print axioms ThermoBlowup.hasDerivAt_vA_curve
#print axioms ThermoBlowup.abs_vAD_le
#print axioms ThermoBlowup.HotReg.RD_le
#print axioms ThermoBlowup.hot_edge_temperature_C1
#print axioms ThermoBlowup.hasDerivAt_hotq_curve
#print axioms ThermoBlowup.abs_hotqD_le
#print axioms ThermoBlowup.abs_edge_epsD_le
#print axioms ThermoBlowup.abs_deltaD_le
#print axioms ThermoBlowup.sqrt_edge_bound
#print axioms ThermoBlowup.hot_edge_fuel_C1
#print axioms ThermoBlowup.UDeriv.of_weight
#print axioms ThermoBlowup.UDeriv.mul_index
#print axioms ThermoBlowup.UDeriv.hasDerivAt_curve
#print axioms ThermoBlowup.integral_exp_neg_le
#print axioms ThermoBlowup.integral_mul_exp_neg_le
#print axioms ThermoBlowup.centroid_deriv_int_le
#print axioms ThermoBlowup.centroid_y_form
#print axioms ThermoBlowup.hot_reaction_le
#print axioms ThermoBlowup.centroid_final_bound
#print axioms ThermoBlowup.hot_centroid_C1
-- Proposition inputv3:all-premises, Step 2 (hot edge data for the reaction interval)
#print axioms ThermoBlowup.abs_edgeH_le
#print axioms ThermoBlowup.abs_edgeHD_le
#print axioms ThermoBlowup.hasDerivAt_edgeH
#print axioms ThermoBlowup.sqrt_hotq
#print axioms ThermoBlowup.kappa_split
#print axioms ThermoBlowup.HotReg.zone_facts
#print axioms ThermoBlowup.hot_zoneHyp
#print axioms ThermoBlowup.hot_kappa_C1
#print axioms ThermoBlowup.hot_centroid_le
-- Proposition inputv3:all-premises, Steps 4-5 (the middle reaction and the ideal centroid)
#print axioms ThermoBlowup.innerTheta_le_two_exp
#print axioms ThermoBlowup.th2_decay
#print axioms ThermoBlowup.J_le_th2
#print axioms ThermoBlowup.hasDerivAt_centroid_prim
#print axioms ThermoBlowup.ideal_centroid_eq
#print axioms ThermoBlowup.idealErr_le
#print axioms ThermoBlowup.hasDerivAt_idealErr
#print axioms ThermoBlowup.abs_idealErrD_le
#print axioms ThermoBlowup.th2_majorant
#print axioms ThermoBlowup.integral_majorant_le
#print axioms ThermoBlowup.reaction_ratio
#print axioms ThermoBlowup.theta_shift_bounds
#print axioms ThermoBlowup.reaction_error_le
#print axioms ThermoBlowup.hasDerivAt_reaction_gap
#print axioms ThermoBlowup.reaction_deriv_bound
#print axioms ThermoBlowup.zone_gap_pointwise
#print axioms ThermoBlowup.centroid_gap_le
#print axioms ThermoBlowup.centroid_gap_lip
-- Proposition inputv3:all-premises, Step 3 (the middle data and centroid)
#print axioms ThermoBlowup.hot_region_bvp_log
#print axioms ThermoBlowup.hotSol_spec
#print axioms ThermoBlowup.zoneAt_spec
#print axioms ThermoBlowup.HotReg.zone_small
#print axioms ThermoBlowup.zoneAt_C1
#print axioms ThermoBlowup.zoneAt_C1_mu
#print axioms ThermoBlowup.lip_of_deriv_window
#print axioms ThermoBlowup.zone_values
#print axioms ThermoBlowup.zone_data_curve
#print axioms ThermoBlowup.zone_data_curve_mu
#print axioms ThermoBlowup.zone_gap_curve
#print axioms ThermoBlowup.zone_gap_curve_mu
#print axioms ThermoBlowup.lip_of_curves
#print axioms ThermoBlowup.HotBoxHyp.reg
#print axioms ThermoBlowup.zone_lip_line
#print axioms ThermoBlowup.zone_lip_mu
#print axioms ThermoBlowup.zMid_eq
#print axioms ThermoBlowup.centroid_gap_lip_pt
#print axioms ThermoBlowup.zMid_value
-- Proposition inputv3:all-premises (complete)
#print axioms ThermoBlowup.ColdFamily.coldA_spec
#print axioms ThermoBlowup.coldSol_spec
#print axioms ThermoBlowup.ColdFamily.cold_map_values
#print axioms ThermoBlowup.ColdFamily.cold_map_curve
#print axioms ThermoBlowup.ColdFamily.cold_lip_line
#print axioms ThermoBlowup.hotCent_value
#print axioms ThermoBlowup.hotA_le
#print axioms ThermoBlowup.hotCent_lip_line
#print axioms ThermoBlowup.hotCent_lip_mu
#print axioms ThermoBlowup.idealErr_lip_line
#print axioms ThermoBlowup.zGapInt_lip_line
#print axioms ThermoBlowup.zGapInt_lip_mu
#print axioms ThermoBlowup.lip_staircase
#print axioms ThermoBlowup.lip_compose_mu
#print axioms ThermoBlowup.scale_facts
#print axioms ThermoBlowup.input_facts
#print axioms ThermoBlowup.InputFacts.lip_R5
#print axioms ThermoBlowup.InputFacts.values
#print axioms ThermoBlowup.InputFacts.matchHyp
#print axioms ThermoBlowup.input_all_premises
#print axioms ThermoBlowup.input_matching
-- Theorem assemblev3:theorem, Step 1 (the assembled profile at a fixed beta)
#print axioms ThermoBlowup.PhysODE.glue
#print axioms ThermoBlowup.middle_phys
#print axioms ThermoBlowup.glue3_phys
#print axioms ThermoBlowup.glue3_integral
#print axioms ThermoBlowup.match_middle_hot
#print axioms ThermoBlowup.cold_flux_normalization
#print axioms ThermoBlowup.match_cold_middle
#print axioms ThermoBlowup.middle_centroid
#print axioms ThermoBlowup.assembled_profile
-- Theorem assemblev3:theorem, Step 2 (the scales and the maximum)
#print axioms ThermoBlowup.hot_w_antitone
#print axioms ThermoBlowup.assembled_scales
#print axioms ThermoBlowup.muK_asymp
#print axioms ThermoBlowup.scale_ratio
#print axioms ThermoBlowup.assembled_mu
-- Theorem assemblev3:theorem, Step 7 (assemblev3:H3a-H3d) and Corollary hotstripv5:referenceinitial for the assembled profile
#print axioms ThermoBlowup.h3a_mid
#print axioms ThermoBlowup.h3a_hot
#print axioms ThermoBlowup.h3b
#print axioms ThermoBlowup.h3c_mid
#print axioms ThermoBlowup.h3c_hot
#print axioms ThermoBlowup.h3d
#print axioms ThermoBlowup.assembled_hot_hyp
#print axioms ThermoBlowup.assembled_reference_bound
#print axioms ThermoBlowup.assembled_reference_initial
-- The regional facts at the matching zero, and Proposition momv4:theorem, equation momv4:mass
#print axioms ThermoBlowup.asm_facts
#print axioms ThermoBlowup.integral_Ioi_affine
#print axioms ThermoBlowup.AsmFacts.cold_mass
#print axioms ThermoBlowup.AsmFacts.mid_pointwise
#print axioms ThermoBlowup.AsmFacts.mid_mass
#print axioms ThermoBlowup.AsmFacts.T0_bounds
#print axioms ThermoBlowup.AsmFacts.hot_mass
#print axioms ThermoBlowup.AsmFacts.far_mass
#print axioms ThermoBlowup.AsmFacts.integral_R_split
#print axioms ThermoBlowup.mom_mass_eq
#print axioms ThermoBlowup.AsmFacts.mom_mass_bound
#print axioms ThermoBlowup.mom_mass
-- Proposition momv4:theorem, equation momv4:hot (q_β ≥ 1/9 on [0, P])
#print axioms ThermoBlowup.AsmFacts.eps_tiny
#print axioms ThermoBlowup.AsmFacts.hot_w_lower
#print axioms ThermoBlowup.AsmFacts.hot_q_lower
#print axioms ThermoBlowup.asm_scale
#print axioms ThermoBlowup.mom_hot_lower
-- Proposition momv4:theorem, equation momv4:hot (∫_0^∞ q_β ≤ 15P)
#print axioms ThermoBlowup.AsmFacts.mid_E_le
#print axioms ThermoBlowup.AsmFacts.E_integral
#print axioms ThermoBlowup.mom_hot_integral
-- Proposition momv4:theorem, equation momv4:hot (P²∫_{P/2}^∞ q_βf_β → 0)
#print axioms ThermoBlowup.AsmFacts.Pb_huge
#print axioms ThermoBlowup.AsmFacts.Pb_ge_Z
#print axioms ThermoBlowup.AsmFacts.hot_tail_mass
#print axioms ThermoBlowup.mom_hot_tail
-- Proposition momv4:theorem, equation momv4:cold-tail
#print axioms ThermoBlowup.AsmFacts.a_le_half_Z
#print axioms ThermoBlowup.AsmFacts.depth_near
#print axioms ThermoBlowup.AsmFacts.depth_far
#print axioms ThermoBlowup.mom_cold_tail
-- Proposition momv4:theorem, equation momv4:cold
#print axioms ThermoBlowup.innerTheta_lip
#print axioms ThermoBlowup.abs_exp_sub_exp_le'
#print axioms ThermoBlowup.AsmFacts.mid_compare
#print axioms ThermoBlowup.poly_exp_Iic
#print axioms ThermoBlowup.AsmFacts.mom_cold_pieces
#print axioms ThermoBlowup.AsmFacts.mom_cold_bound
#print axioms ThermoBlowup.mom_cold
-- Proposition momv4:theorem, equation momv4:fourth
#print axioms ThermoBlowup.integral_interval_affine
#print axioms ThermoBlowup.pow_four_th2_le
#print axioms ThermoBlowup.fourth_ideal
#print axioms ThermoBlowup.pow_four_le_exp'
#print axioms ThermoBlowup.th2_eq_qtheta
#print axioms ThermoBlowup.AsmFacts.mid_reaction_compare
#print axioms ThermoBlowup.AsmFacts.mom_fourth_pieces
#print axioms ThermoBlowup.AsmFacts.fourth_positions
#print axioms ThermoBlowup.AsmFacts.mom_fourth_bound
#print axioms ThermoBlowup.mom_fourth
-- Lemma extcutv4:tails for the constructed family
#print axioms ThermoBlowup.asmP_congr
#print axioms ThermoBlowup.AsmFacts.loglog_le
#print axioms ThermoBlowup.AsmFacts.beta_le_Pb
#print axioms ThermoBlowup.AsmFacts.hot_mass_from
#print axioms ThermoBlowup.AsmFacts.hot_tail_from
#print axioms ThermoBlowup.AsmFacts.cold_tail_from
#print axioms ThermoBlowup.AsmFacts.E_global
#print axioms ThermoBlowup.AsmFacts.P_bounds
#print axioms ThermoBlowup.ext_tails
#print axioms ThermoBlowup.ext_coefficients
-- Lemma extcutv4:relative, regional derivative facts
#print axioms ThermoBlowup.zoneSol_energy
#print axioms ThermoBlowup.zoneAt_energy
#print axioms ThermoBlowup.sub_le_sub_of_hasDerivAt_le_Ioo
#print axioms ThermoBlowup.abs_sub_le_of_hasDerivAt_Ioo
#print axioms ThermoBlowup.rel_facts
-- Lemma extcutv4:relative, the ideal profile and the middle interval
#print axioms ThermoBlowup.abs_log_le_two_mul
#print axioms ThermoBlowup.le_of_right_limit
#print axioms ThermoBlowup.continuous_innerTheta'
#print axioms ThermoBlowup.continuous_thw'
#print axioms ThermoBlowup.thw_lip
#print axioms ThermoBlowup.cold_thw_near_one
#print axioms ThermoBlowup.hot_thw_ratio
#print axioms ThermoBlowup.AsmFacts.mid_rel
-- Lemma extcutv4:relative, the cold interface and the extended cold interval
#print axioms ThermoBlowup.AsmFacts.mid_rel_closed
#print axioms ThermoBlowup.AsmFacts.cold_exp_le_one
#print axioms ThermoBlowup.AsmFacts.hasDerivAt_gaussFactor
#print axioms ThermoBlowup.AsmFacts.gaussFactor_bounds
#print axioms ThermoBlowup.AsmFacts.cold_rel
-- Lemma extcutv4:relative, the extended hot interval
#print axioms ThermoBlowup.AsmFacts.hot_rel
-- Lemma extcutv4:relative, the explicit and the maximum-defined scales
#print axioms ThermoBlowup.AsmFacts.rel_explicit
#print axioms ThermoBlowup.AsmFacts.rel_P
#print axioms ThermoBlowup.AsmFacts.hasDerivAt_momF
#print axioms ThermoBlowup.AsmFacts.hasDerivAt_log_momQ
#print axioms ThermoBlowup.ext_relative
-- Equation profile:bridge-result, the absolute comparison on the strip
#print axioms ThermoBlowup.ext_bridge
-- Lemma extcutv4:tails, the explicit tails
#print axioms ThermoBlowup.AsmFacts.a_le_Pb
#print axioms ThermoBlowup.AsmFacts.hot_slope_lower
#print axioms ThermoBlowup.AsmFacts.hot_fuel_decay
#print axioms ThermoBlowup.AsmFacts.hot_mass_from'
#print axioms ThermoBlowup.AsmFacts.hot_tail_from'
#print axioms ThermoBlowup.ext_explicit_tails
-- Theorem assemblev3:theorem, smoothness in ξ
#print axioms ThermoBlowup.derivWithin_of_hasDerivAt
#print axioms ThermoBlowup.physODE_contDiffOn
#print axioms ThermoBlowup.AsmFacts.contDiffOn_profile
#print axioms ThermoBlowup.profile_smooth
-- Section cutv3, the regional constructions at admissible cuts
#print axioms ThermoBlowup.ColdFamily.cold_region_bvp_unif
#print axioms ThermoBlowup.ColdFamily.cold_region_edge_unif
#print axioms ThermoBlowup.ColdFamily.cold_region_C1_unif
#print axioms ThermoBlowup.ColdFamily.cold_map_values_unif
#print axioms ThermoBlowup.ColdFamily.cold_map_curve_unif
#print axioms ThermoBlowup.ColdFamily.cold_lip_line_unif
#print axioms ThermoBlowup.acRoot_congr
#print axioms ThermoBlowup.scale_factsF
#print axioms ThermoBlowup.matchDataF_self
#print axioms ThermoBlowup.input_factsF
#print axioms ThermoBlowup.InputFactsF.matchHyp
#print axioms ThermoBlowup.input_all_premisesF
-- Lemma cutv3:overlap (recut at a larger admissible cut)
#print axioms ThermoBlowup.phys_to_zone
#print axioms ThermoBlowup.recut_cold
#print axioms ThermoBlowup.recut_hot
#print axioms ThermoBlowup.Wd_mono
#print axioms ThermoBlowup.depth_le_of_le_one
#print axioms ThermoBlowup.recut_delta
#print axioms ThermoBlowup.theta_log_lip
#print axioms ThermoBlowup.recut_zone
#print axioms ThermoBlowup.match_of_values
#print axioms ThermoBlowup.AsmFacts.recut_geom
#print axioms ThermoBlowup.AsmFacts.recut_lam
#print axioms ThermoBlowup.AsmFacts.recut_s
#print axioms ThermoBlowup.AsmFacts.recut_theta
#print axioms ThermoBlowup.AsmFacts.recut_hot_delta
#print axioms ThermoBlowup.asmFF_self
#print axioms ThermoBlowup.recut_core
#print axioms ThermoBlowup.recut_zero
#print axioms ThermoBlowup.recut_zero_unique
-- Lemma matchv3:parameter-C1 / Corollary cutv3:global-C1 for the constructed family (fixed-cut branch)
#print axioms ThermoBlowup.ode_initial_deriv_unif
#print axioms ThermoBlowup.ode_initial_uniform_back
#print axioms ThermoBlowup.zstate_abs_le
#print axioms ThermoBlowup.zstate_uderiv
#print axioms ThermoBlowup.zone_param_uderiv
#print axioms ThermoBlowup.zoneAt_uderiv
#print axioms ThermoBlowup.UDeriv.mul_index_left
#print axioms ThermoBlowup.zMid_curve
#print axioms ThermoBlowup.LambdaM_curve
#print axioms ThermoBlowup.coldF_curve
#print axioms ThermoBlowup.MatchInputs.Gt_differentiableAt
#print axioms ThermoBlowup.MatchHyp.Gt_lip
#print axioms ThermoBlowup.branch_hasDerivAt_of_lines
#print axioms ThermoBlowup.matchF_line
#print axioms ThermoBlowup.mZero_spec
#print axioms ThermoBlowup.recut_margins
#print axioms ThermoBlowup.branch_velocity_le
#print axioms ThermoBlowup.log_shift24
#print axioms ThermoBlowup.fixedCut_branch
#print axioms ThermoBlowup.norm5_le
#print axioms ThermoBlowup.coldF_beta_lip
#print axioms ThermoBlowup.closedBall_sub_boxF
#print axioms ThermoBlowup.matchDataF_E_diff
#print axioms ThermoBlowup.matchDataF_lead5
#print axioms ThermoBlowup.fixedCut_velocity
#print axioms ThermoBlowup.fixedCut_C1
#print axioms ThermoBlowup.lip_of_local_deriv
#print axioms ThermoBlowup.fixedCut_global
-- Proposition check:criticalchart for the constructed family
#print axioms ThermoBlowup.famF_facts
#print axioms ThermoBlowup.famH_tendsto
#print axioms ThermoBlowup.famH_hasDerivAt
#print axioms ThermoBlowup.critical_chart_family
-- Assumption directv4:hyp:H (H1)-(H4) for the constructed family (Corollary directv4:actual)
#print axioms ThermoBlowup.log_le_quarter
#print axioms ThermoBlowup.rpow_L_bounds
#print axioms ThermoBlowup.profile_H1_scales
#print axioms ThermoBlowup.profile_H1_fuel
#print axioms ThermoBlowup.profile_hyp_H
-- Lemma zonev3:C1 along general parameter curves; Theorem assemblev3:theorem, Steps 4-5 (parameter-functions on the cold region and the reaction interval)
#print axioms ThermoBlowup.ZoneHyp.zParD_bounds_gen
#print axioms ThermoBlowup.zone_C1_gen
#print axioms ThermoBlowup.zoneAt_C1_gen
#print axioms ThermoBlowup.thw_mul_le
#print axioms ThermoBlowup.mid_param
#print axioms ThermoBlowup.ColdData.logderiv_anti
#print axioms ThermoBlowup.UDeriv.fixed_xi
#print axioms ThermoBlowup.kernelB_le_two
#print axioms ThermoBlowup.cold_param
-- Lemma hotv3:construction, hotv3:rhoparameter with the paper's constant; Theorem assemblev3:theorem, Step 6 (parameter-functions on the hot half-line)
#print axioms ThermoBlowup.hot_cand_rho_sharp
#print axioms ThermoBlowup.hot_region_C1_sharp
#print axioms ThermoBlowup.integral_inv_sq_le
#print axioms ThermoBlowup.hot_param
-- Corollary cutv3:global-C1 at the cuts beta0*e^kappa, kappa in [1/48, 1/24]; Theorem assemblev3:theorem, parameter-functions at every point
#print axioms ThermoBlowup.log_shiftK
#print axioms ThermoBlowup.fixedCut_branchK
#print axioms ThermoBlowup.fixedCut_velocityK
#print axioms ThermoBlowup.mid_paramK
#print axioms ThermoBlowup.cold_paramK
#print axioms ThermoBlowup.hot_paramK
#print axioms ThermoBlowup.param_functions
#print axioms ThermoBlowup.param_functions_eta
-- Nearby profiles of the constructed family (scale relations and first-parameter bounds for ct17:transfer, reactbridgev5:near)
#print axioms ThermoBlowup.exp_three_tenths_le
#print axioms ThermoBlowup.nearby_profiles
-- Lemma mixedreactv4:thermal for the constructed family (cold and hot shapes, half ratio)
#print axioms ThermoBlowup.thermalV_eq_Wd
#print axioms ThermoBlowup.depth_one_eq_integral
#print axioms ThermoBlowup.depth_one_ge
#print axioms ThermoBlowup.depth_ratio_bounds
#print axioms ThermoBlowup.V_lower_near
#print axioms ThermoBlowup.depth_near_ratio
#print axioms ThermoBlowup.Pstar_near_le
#print axioms ThermoBlowup.innerTheta_near_line
#print axioms ThermoBlowup.AsmFacts.mid_line
#print axioms ThermoBlowup.AsmFacts.edge_depth
#print axioms ThermoBlowup.AsmFacts.thermal_shape
#print axioms ThermoBlowup.asm_cold_low
#print axioms ThermoBlowup.thermal_shapes
#print axioms ThermoBlowup.thermal_halfratio
-- Lemma reactbridgev5:reserve for the constructed family
#print axioms ThermoBlowup.Pstar_scale
#print axioms ThermoBlowup.reserve_multiplier_family
#print axioms ThermoBlowup.AsmFacts.continuous_E_max
#print axioms ThermoBlowup.reserve_transfer_family
-- The sharp fuel parameter bound of the constructed family
#print axioms ThermoBlowup.param_fuel_sharp
-- Lemma pinmodesv4:F0 for the constructed family
#print axioms ThermoBlowup.AsmFacts.f_envelope
#print axioms ThermoBlowup.integrableOn_poly4_gw
#print axioms ThermoBlowup.F0_family
-- Corollary greenV4:tails for the constructed family
#print axioms ThermoBlowup.green_tails_family
-- Hypothesis (H6) for the constructed family
#print axioms ThermoBlowup.profile_H6
-- The geometric column F_a of the constructed family (derivative bounds, (H9), pairmeasurev4 input)
#print axioms ThermoBlowup.AsmFacts.mid_f_le
#print axioms ThermoBlowup.AsmFacts.edge_f_le
#print axioms ThermoBlowup.AsmFacts.mid_deriv
#print axioms ThermoBlowup.AsmFacts.hot_deriv
#print axioms ThermoBlowup.asm_cold_deriv
#print axioms ThermoBlowup.Fa_family
-- Lemma highv4:coefficients for the constructed family (coefficient bounds and pin slopes)
#print axioms ThermoBlowup.innerF_lip
#print axioms ThermoBlowup.theta_slope_pin
#print axioms ThermoBlowup.AsmFacts.coefficients
#print axioms ThermoBlowup.AsmFacts.pin_slopes
#print axioms ThermoBlowup.high_coefficients_family
-- Hypothesis (H5) for the constructed family
#print axioms ThermoBlowup.profile_H5
-- The limit of Theorem centralpinv4:theorem
#print axioms ThermoBlowup.centralpin_limit
-- The parameter derivative of the temperature in the Gaussian space (part of (H7))
#print axioms ThermoBlowup.Wdot_family
-- Hypothesis (H8), the fuel flux part, for the constructed family
#print axioms ThermoBlowup.profile_H8_flux
-- The first bound of (H9) on the cold region for the constructed family
#print axioms ThermoBlowup.Wd_le_linear
#print axioms ThermoBlowup.cold_Fav
-- Lemma uc8:Fanorm for the constructed family
#print axioms ThermoBlowup.gw_edge_tail_le
#print axioms ThermoBlowup.gw_near_one
#print axioms ThermoBlowup.cold_u_weight
#print axioms ThermoBlowup.mu_exp_le
#print axioms ThermoBlowup.cold_u_final
#print axioms ThermoBlowup.cold_v_weight
#print axioms ThermoBlowup.Ioi_split_bound
#print axioms ThermoBlowup.Fanorm_family
-- The dilation bound of (H7) for the constructed family
#print axioms ThermoBlowup.deriv_xfp
#print axioms ThermoBlowup.deriv_xwp
#print axioms ThermoBlowup.DFa_pointwise
#print axioms ThermoBlowup.weight_sq_le
#print axioms ThermoBlowup.pow4_gw_le
#print axioms ThermoBlowup.DFa_majorant
#print axioms ThermoBlowup.DFa_family
-- Parameter derivatives of the Gaussian fluxes for the constructed family
#print axioms ThermoBlowup.hasDerivAt_gw_param
#print axioms ThermoBlowup.tendsto_half_step
#print axioms ThermoBlowup.aesm_param_deriv
#print axioms ThermoBlowup.gw_param_integral_deriv
#print axioms ThermoBlowup.hasDerivAt_gw_x
#print axioms ThermoBlowup.flux_rep_w
#print axioms ThermoBlowup.flux_rep_f
#print axioms ThermoBlowup.mZero_neumann
#print axioms ThermoBlowup.fam_point
#print axioms ThermoBlowup.flux_w_param_deriv
#print axioms ThermoBlowup.flux_f_param_deriv
-- (H8), the parameter-derivative bound of the fuel gradient, for the constructed family
#print axioms ThermoBlowup.profile_H8_Dfdot
-- The parameter derivative of the fuel value and the (H8) cancellation for the constructed family
#print axioms ThermoBlowup.mZero_f0
#print axioms ThermoBlowup.fam_ball
#print axioms ThermoBlowup.fuel_value_param
#print axioms ThermoBlowup.profile_H8_fdot
-- The spatial derivative of the parameter derivative of the fuel
#print axioms ThermoBlowup.fuel_dot_xderiv
-- Gaussian fluxes from infinity and their parameter derivatives
#print axioms ThermoBlowup.gw_anti
#print axioms ThermoBlowup.gw_param_integral_deriv_Ioi
#print axioms ThermoBlowup.gw_mul_tendsto_zero
#print axioms ThermoBlowup.total_flux_zero
#print axioms ThermoBlowup.fam_ball_global
#print axioms ThermoBlowup.flux_param_deriv_tail
-- The weighted reaction mass of the constructed family
#print axioms ThermoBlowup.mul_exp_neg_hundredth_le
#print axioms ThermoBlowup.react_weighted_mass
-- The temperature value and its parameter derivative: dot-w' and the spatial derivative of dot-w
#print axioms ThermoBlowup.thermal_value_param
#print axioms ThermoBlowup.thermal_dot_xderiv
-- Pointwise bounds of the parameter derivatives of the gradients
#print axioms ThermoBlowup.tail_integral_bound
#print axioms ThermoBlowup.exp_gw_shift
#print axioms ThermoBlowup.abs_pull
#print axioms ThermoBlowup.fuel_inner_bound
#print axioms ThermoBlowup.final_combine
#print axioms ThermoBlowup.fadot_pointwise
-- (H7) for the constructed family
#print axioms ThermoBlowup.sq_weight_bound
#print axioms ThermoBlowup.dg_sq_le
#print axioms ThermoBlowup.H7_assemble
#print axioms ThermoBlowup.H7_family
-- Lemma fuelcommonv4:core for the constructed family
#print axioms ThermoBlowup.core_cold_estimate
#print axioms ThermoBlowup.core_envelope_family
#print axioms ThermoBlowup.core_family
-- Lemma centralprojv4:profile for the constructed family
#print axioms ThermoBlowup.split_integrable
#print axioms ThermoBlowup.cold_sq_bound
#print axioms ThermoBlowup.gauss_close_family
#print axioms ThermoBlowup.reaction_mass_family
-- Lemma directv4:tail-growth, complete
#print axioms ThermoBlowup.abs_linear_integral
#print axioms ThermoBlowup.seg_bound
#print axioms ThermoBlowup.local_estimate
#print axioms ThermoBlowup.window_deriv
#print axioms ThermoBlowup.amgm_le
#print axioms ThermoBlowup.window_L2
#print axioms ThermoBlowup.tail_prelim
#print axioms ThermoBlowup.integral_t_gw_Ioi
#print axioms ThermoBlowup.tail_flux_deriv_bound
#print axioms ThermoBlowup.rpow_neg_three_halves
#print axioms ThermoBlowup.rpow_neg_half
#print axioms ThermoBlowup.fuel_flux_identity
#print axioms ThermoBlowup.tail_growth_full
-- The hot profile bounds for the constructed family
#print axioms ThermoBlowup.log_le_two_sqrt
#print axioms ThermoBlowup.hot_profile_family
-- The hot suppression of the parameter derivative of the fuel
#print axioms ThermoBlowup.hot_fdot_family
-- Lemma fimiv7:P32 for the constructed family: the prepared norms of F0 and the parameter derivative
#print axioms ThermoBlowup.prepNorm_le
#print axioms ThermoBlowup.rpow_three_halves_eq
#print axioms ThermoBlowup.sqrt_add_le_add
#print axioms ThermoBlowup.sqrt_integral_div_sq
#print axioms ThermoBlowup.P32_family
-- Lemma hotfuelv5:profile for the constructed family: Mills bounds, Gaussian integration by parts at infinity, the hot profile bounds
#print axioms ThermoBlowup.gw_tendsto_zero
#print axioms ThermoBlowup.gw_eq_exp
#print axioms ThermoBlowup.mills_upper_gw
#print axioms ThermoBlowup.mills_lower
#print axioms ThermoBlowup.gw_tail_power
#print axioms ThermoBlowup.gauss_ibp
#print axioms ThermoBlowup.log_window
#print axioms ThermoBlowup.hot_fuel_core
#print axioms ThermoBlowup.hot_fuel_profile_family
-- Theorem geomprepv4:theorem for the constructed family: the prepared norms of DF_a, DG and the parameter derivative of F_a
#print axioms ThermoBlowup.gw_poly_tendsto_zero
#print axioms ThermoBlowup.mills_cubic
#print axioms ThermoBlowup.AsmFacts.react_sup
#print axioms ThermoBlowup.react_sup_family
#print axioms ThermoBlowup.DF_strip_bound
#print axioms ThermoBlowup.DF_hot_bound
#print axioms ThermoBlowup.tail_term_bound
#print axioms ThermoBlowup.psi_hot_bound
#print axioms ThermoBlowup.fadot_hot_core
#print axioms ThermoBlowup.DFa_pointwise_family
#print axioms ThermoBlowup.flux_f_tail_named
#print axioms ThermoBlowup.fadot_hot_family
#print axioms ThermoBlowup.prepNorm_col_le
#print axioms ThermoBlowup.geomprep_family
-- Lemma hotflatv5:reference, the profile part, for the constructed family
#print axioms ThermoBlowup.hot_flat_reference_family
-- Hermite completeness: polynomial density in Gaussian L² (on the line and, with even polynomials, on the Neumann half-line)
#print axioms ThermoBlowup.gauss_lin_le
#print axioms ThermoBlowup.gauss_exp_moment
#print axioms ThermoBlowup.gauss_poly_complete
#print axioms ThermoBlowup.integrable_comp_abs_of_Ioi
#print axioms ThermoBlowup.gauss_even_poly_complete
-- The Ornstein-Uhlenbeck spectral basis: Hermite polynomials, orthogonality, norms, completeness on the Neumann half-line, eigen-relations and the dilation action
#print axioms ThermoBlowup.hermite_derivative
#print axioms ThermoBlowup.hermite_rec
#print axioms ThermoBlowup.hermite_ode
#print axioms ThermoBlowup.integrable_pow_gauss
#print axioms ThermoBlowup.integrable_aeval_gauss
#print axioms ThermoBlowup.gauss_half
#print axioms ThermoBlowup.integrable_aeval_gamma
#print axioms ThermoBlowup.ou_symm
#print axioms ThermoBlowup.hermite_ode_eval
#print axioms ThermoBlowup.hermite_orthogonal
#print axioms ThermoBlowup.hermite_deriv_eval
#print axioms ThermoBlowup.hermite_norm_succ
#print axioms ThermoBlowup.hermite_norm
#print axioms ThermoBlowup.hermite_even_neg
#print axioms ThermoBlowup.gauss_scale
#print axioms ThermoBlowup.hermite_even_orthogonal_Ioi
#print axioms ThermoBlowup.integrableOn_f_pow_gauss
#print axioms ThermoBlowup.hermite_even_complete
#print axioms ThermoBlowup.hermite_scaled_ou
#print axioms ThermoBlowup.hermite_scaled_dilation
#print axioms ThermoBlowup.hermite_even_norm_Ioi
#print axioms ThermoBlowup.hermite_shift_coeff
-- The Hermite Hilbert basis of the Neumann Gaussian space L²((0,∞), e^{-ax²/2}dx)
#print axioms ThermoBlowup.ouW_pos
#print axioms ThermoBlowup.integral_ouMeasure
#print axioms ThermoBlowup.ouMeasure_ac
#print axioms ThermoBlowup.ouMeasure_ac'
#print axioms ThermoBlowup.hermC_sq
#print axioms ThermoBlowup.hermC_pos
#print axioms ThermoBlowup.integral_hermFun_mul
#print axioms ThermoBlowup.memLp_hermFun
#print axioms ThermoBlowup.orthonormal_hermLp
#print axioms ThermoBlowup.real_eq_zero_of_orth
#print axioms ThermoBlowup.hermLp_orthogonal_eq_bot
#print axioms ThermoBlowup.hermiteBasis_apply
-- Lemma framev4:lemma in the Hermite basis: the free resolvent, Γ_z x∂ₓ and the frame multiplier B_z
#print axioms ThermoBlowup.memℓp_weight
#print axioms ThermoBlowup.lpDiag_norm_le
#print axioms ThermoBlowup.lpShift_norm_le
#print axioms ThermoBlowup.frame_den_lower
#print axioms ThermoBlowup.frame_den_ge
#print axioms ThermoBlowup.resCoeff_mul
#print axioms ThermoBlowup.resCoeff_le
#print axioms ThermoBlowup.dilDiag_le
#print axioms ThermoBlowup.dilShift_le
#print axioms ThermoBlowup.norm_hermOp_le
#print axioms ThermoBlowup.hermOp_basis
#print axioms ThermoBlowup.lpDiag_single
#print axioms ThermoBlowup.lpShift_single_succ
#print axioms ThermoBlowup.lpShift_single_zero
#print axioms ThermoBlowup.freeResolvent_hermite
#print axioms ThermoBlowup.dilResolvent_hermite_zero
#print axioms ThermoBlowup.dilResolvent_hermite_succ
#print axioms ThermoBlowup.frameB_hermite_zero
#print axioms ThermoBlowup.frameB_hermite_succ
#print axioms ThermoBlowup.norm_freeResolvent_le
#print axioms ThermoBlowup.norm_dilResolvent_le
#print axioms ThermoBlowup.framev4_bounds
#print axioms ThermoBlowup.norm_frameB_le
#print axioms ThermoBlowup.hermiteBasis_mem_ouDomain
#print axioms ThermoBlowup.ouGen_hermite
#print axioms ThermoBlowup.freeResolvent_mem_ouDomain
#print axioms ThermoBlowup.resolvent_right_inverse
#print axioms ThermoBlowup.resolvent_left_inverse
#print axioms ThermoBlowup.hasDerivAt_hermFun
#print axioms ThermoBlowup.hasDerivAt_hermDeriv
#print axioms ThermoBlowup.hermFun_ou
#print axioms ThermoBlowup.hermC_shift
#print axioms ThermoBlowup.hermFun_dilation
#print axioms ThermoBlowup.hermFun_second
#print axioms ThermoBlowup.dilResolvent_extends
#print axioms ThermoBlowup.frameB_extends
#print axioms ThermoBlowup.hermite_deriv_odd_neg
#print axioms ThermoBlowup.integrableOn_hermDeriv_mul
#print axioms ThermoBlowup.integral_hermDeriv_mul
#print axioms ThermoBlowup.integral_norm_sq_hermDeriv_sum
#print axioms ThermoBlowup.repr_sum_hermite
#print axioms ThermoBlowup.formNormSq_sum
#print axioms ThermoBlowup.repr_dilResolvent
#print axioms ThermoBlowup.repr_frameB
#print axioms ThermoBlowup.frameB_coeff_bound
#print axioms ThermoBlowup.frameB_form_bound
#print axioms ThermoBlowup.framev4_lemma
-- Lemma centralprojv4:frame: the frame multiplier with its residue separated
#print axioms ThermoBlowup.den_ge_small
#print axioms ThermoBlowup.resCoeff_le_small
#print axioms ThermoBlowup.resCoeff_mul_small
#print axioms ThermoBlowup.bregDiag_le
#print axioms ThermoBlowup.bregShift_le
#print axioms ThermoBlowup.repr_frameBreg
#print axioms ThermoBlowup.frameD_apply
#print axioms ThermoBlowup.repr_frameD
#print axioms ThermoBlowup.frameB_split
#print axioms ThermoBlowup.frameBreg_hermite_zero
#print axioms ThermoBlowup.hermFun_zero
#print axioms ThermoBlowup.frameBreg_one
#print axioms ThermoBlowup.norm_frameBreg_le
#print axioms ThermoBlowup.norm_frameBreg_le_four
#print axioms ThermoBlowup.form_coeff_bound
#print axioms ThermoBlowup.frameBreg_form_bound
#print axioms ThermoBlowup.sqrt_shift_le
#print axioms ThermoBlowup.bregDiagD_le
#print axioms ThermoBlowup.bregShiftD_le
#print axioms ThermoBlowup.lpDiag_sub_sub_smul
#print axioms ThermoBlowup.bregL_remainder
#print axioms ThermoBlowup.hasDerivAt_bregL
#print axioms ThermoBlowup.hasDerivAt_frameBreg
#print axioms ThermoBlowup.differentiableOn_frameBreg
#print axioms ThermoBlowup.analyticAt_frameBreg
#print axioms ThermoBlowup.ouGen_coeff_zero
#print axioms ThermoBlowup.frameD_hermite
#print axioms ThermoBlowup.centralprojv4_frame
-- Theorem fuelv4:theorem in the natural fuel space: realization, gap, eigenvalues, resolvent and pole decomposition
#print axioms ThermoBlowup.ae_ouMeasure_of_pos
#print axioms ThermoBlowup.integrableOn_ouW_mul
#print axioms ThermoBlowup.integral_ouMeasure_real
#print axioms ThermoBlowup.memLp_aeval_scaled
#print axioms ThermoBlowup.memLp_hermFun_real
#print axioms ThermoBlowup.memLp_hermDeriv_real
#print axioms ThermoBlowup.memLp_of_poly_growth
#print axioms ThermoBlowup.integrableOn_ouW_mul_of_memLp
#print axioms ThermoBlowup.hermDeriv_at_zero
#print axioms ThermoBlowup.hasDerivAt_ouW
#print axioms ThermoBlowup.aestronglyMeasurable_ouMeasure_of_continuousOn
#print axioms ThermoBlowup.repr_toLp_real
#print axioms ThermoBlowup.memLp_complex
#print axioms ThermoBlowup.mulOp_memLp
#print axioms ThermoBlowup.mulOp_ae
#print axioms ThermoBlowup.inner_mulOp
#print axioms ThermoBlowup.norm_sq_eq_integral
#print axioms ThermoBlowup.re_inner_mulOp_self
#print axioms ThermoBlowup.re_inner_mulOp_le
#print axioms ThermoBlowup.inner_self_complex
#print axioms ThermoBlowup.inner_eq_tsum_repr
#print axioms ThermoBlowup.norm_sq_eq_tsum_repr
#print axioms ThermoBlowup.summable_repr_sq
#print axioms ThermoBlowup.inner_ouGen
#print axioms ThermoBlowup.summable_form
#print axioms ThermoBlowup.re_inner_ouGen
#print axioms ThermoBlowup.form_ge
#print axioms ThermoBlowup.fuelOp_add
#print axioms ThermoBlowup.fuelOp_smul
#print axioms ThermoBlowup.inner_fuelOp
#print axioms ThermoBlowup.fuelOp_form_ge
#print axioms ThermoBlowup.fuelOp_gap
#print axioms ThermoBlowup.fuelOp_inner_self_im
#print axioms ThermoBlowup.fuelOp_eigen
#print axioms ThermoBlowup.fuelOp_lower_perp
#print axioms ThermoBlowup.fuelShift_apply
#print axioms ThermoBlowup.fuelProj_apply
#print axioms ThermoBlowup.inner_sub_fuelProj
#print axioms ThermoBlowup.norm_sub_fuelProj_le
#print axioms ThermoBlowup.fuel_V_bound
#print axioms ThermoBlowup.fuel_K_nonneg
#print axioms ThermoBlowup.fuelHyp_of_profile
#print axioms ThermoBlowup.fuelv4_natural
#print axioms ThermoBlowup.ClassicalNeumann.memLp0
#print axioms ThermoBlowup.ClassicalNeumann.memLp1
#print axioms ThermoBlowup.ClassicalNeumann.memLpOU
#print axioms ThermoBlowup.ClassicalNeumann.ibp_hermite
#print axioms ThermoBlowup.ClassicalNeumann.repr_toH
#print axioms ThermoBlowup.ClassicalNeumann.repr_ouH
#print axioms ThermoBlowup.ClassicalNeumann.mem_ouDomain
#print axioms ThermoBlowup.ClassicalNeumann.ouGen_eq
#print axioms ThermoBlowup.FuelHyp.F_ne
#print axioms ThermoBlowup.FuelHyp.decomp
#print axioms ThermoBlowup.FuelHyp.inner_F_shift
#print axioms ThermoBlowup.FuelHyp.lower
#print axioms ThermoBlowup.FuelHyp.closed
#print axioms ThermoBlowup.FuelHyp.min_pos
#print axioms ThermoBlowup.FuelHyp.shift_injective
#print axioms ThermoBlowup.FuelHyp.range_closed
#print axioms ThermoBlowup.FuelHyp.range_dense
#print axioms ThermoBlowup.FuelHyp.shift_surjective
#print axioms ThermoBlowup.FuelHyp.resolvent_mem
#print axioms ThermoBlowup.FuelHyp.shift_resolvent
#print axioms ThermoBlowup.FuelHyp.resolvent_shift
#print axioms ThermoBlowup.FuelHyp.norm_resolvent_le
#print axioms ThermoBlowup.FuelHyp.resolvent_F
#print axioms ThermoBlowup.FuelHyp.resolvent_perp
#print axioms ThermoBlowup.FuelHyp.pole_decomposition
#print axioms ThermoBlowup.FuelHyp.natural_resolvent
-- Theorem fuelcommonv4:resolvent: the common-weight scalar fuel operator in Hermite coordinates
#print axioms ThermoBlowup.thetaC_le
#print axioms ThermoBlowup.thetaShift_apply
#print axioms ThermoBlowup.norm_thetaShift_le
#print axioms ThermoBlowup.norm_drift_lt
#print axioms ThermoBlowup.lamUnit_val
#print axioms ThermoBlowup.lamUnit_apply
#print axioms ThermoBlowup.commonOp_add
#print axioms ThermoBlowup.commonOp_smul
#print axioms ThermoBlowup.repr_commonOp
#print axioms ThermoBlowup.hermOp_hermOp
#print axioms ThermoBlowup.hermOp_one
#print axioms ThermoBlowup.ouGen_closed
#print axioms ThermoBlowup.commonOp_closed
#print axioms ThermoBlowup.kappaC_le
#print axioms ThermoBlowup.norm_mulOp_le
#print axioms ThermoBlowup.norm_unit_inv_apply_le
#print axioms ThermoBlowup.norm_kShift_le
#print axioms ThermoBlowup.shift_free_identity
#print axioms ThermoBlowup.commonOp_large_surj
#print axioms ThermoBlowup.summable_g
#print axioms ThermoBlowup.memℓp_seqA
#print axioms ThermoBlowup.memℓp_seqB
#print axioms ThermoBlowup.hasSum_formD2
#print axioms ThermoBlowup.formD2_nonneg
#print axioms ThermoBlowup.norm_seqA_sq
#print axioms ThermoBlowup.hasSum_telescope
#print axioms ThermoBlowup.re_inner_seqB_seqA
#print axioms ThermoBlowup.norm_inner_seqB_seqA_sq
#print axioms ThermoBlowup.hasSum_inner_repr
#print axioms ThermoBlowup.inner_lam_ouGen
#print axioms ThermoBlowup.poincare_perp
#print axioms ThermoBlowup.mulOp_inner_self_im
#print axioms ThermoBlowup.commonOp_inner
#print axioms ThermoBlowup.commonOp_realform
#print axioms ThermoBlowup.commonOp_imag
#print axioms ThermoBlowup.commonOp_apriori
#print axioms ThermoBlowup.commonProj_apply
#print axioms ThermoBlowup.inner_sub_commonProj
#print axioms ThermoBlowup.commonProj_of_perp
#print axioms ThermoBlowup.fuelcommonv4_resolvent
#print axioms ThermoBlowup.CommonHyp.he
#print axioms ThermoBlowup.CommonHyp.apriori
#print axioms ThermoBlowup.CommonHyp.unique
#print axioms ThermoBlowup.CommonHyp.solution_operator
#print axioms ThermoBlowup.CommonHyp.norm_solution_le
#print axioms ThermoBlowup.CommonHyp.step
#print axioms ThermoBlowup.CommonHyp.surj_all
#print axioms ThermoBlowup.CommonHyp.regRes_spec
#print axioms ThermoBlowup.CommonHyp.regRes_unique
#print axioms ThermoBlowup.CommonHyp.norm_regRes_le
#print axioms ThermoBlowup.CommonHyp.regRes_of_perp
#print axioms ThermoBlowup.CommonHyp.pole_decomposition
#print axioms ThermoBlowup.CommonHyp.regRes_identity
#print axioms ThermoBlowup.CommonHyp.Rm_eq
#print axioms ThermoBlowup.CommonHyp.norm_Rm_le
#print axioms ThermoBlowup.CommonHyp.hasDerivAt_Rm
#print axioms ThermoBlowup.CommonHyp.iteratedDeriv_Rm
#print axioms ThermoBlowup.CommonHyp.regRes_pow_bound
#print axioms ThermoBlowup.CommonHyp.norm_iteratedDeriv_Rm_le
#print axioms ThermoBlowup.CommonHyp.resolvent_le
-- Theorem fuelcommonv4:resolvent: the hypotheses for a classical profile
#print axioms ThermoBlowup.hermite_adj_dilation
#print axioms ThermoBlowup.hermFun_adj_dilation
#print axioms ThermoBlowup.commonOp_classical
#print axioms ThermoBlowup.inner_toLp_real
#print axioms ThermoBlowup.commonOp_classical_toLp
#print axioms ThermoBlowup.hasSum_inner_commonOp
#print axioms ThermoBlowup.left_null_of_basis
#print axioms ThermoBlowup.abs_aeval_le
#print axioms ThermoBlowup.scaled_poly_growth
#print axioms ThermoBlowup.pow_le_pow_add
#print axioms ThermoBlowup.continuous_hermDeriv2
#print axioms ThermoBlowup.hermClassical
#print axioms ThermoBlowup.hermClassical_toH
#print axioms ThermoBlowup.integral_Ioi_pos
#print axioms ThermoBlowup.hermC_zero_sq
#print axioms ThermoBlowup.ouW_eq_exp
#print axioms ThermoBlowup.ouW_div_eq_exp
#print axioms ThermoBlowup.ouW_mul_nullFun
#print axioms ThermoBlowup.nullFun_ratio_le
#print axioms ThermoBlowup.abs_nullFun_le
#print axioms ThermoBlowup.memLp_nullFun
#print axioms ThermoBlowup.commonOp_profile_zero
#print axioms ThermoBlowup.inner_nullH_commonOp_basis
#print axioms ThermoBlowup.inner_nullH_toH
#print axioms ThermoBlowup.integral_f_sq_pos
#print axioms ThermoBlowup.nullH_Ch
#print axioms ThermoBlowup.commonHyp_of_profile
#print axioms ThermoBlowup.ClassicalNeumann.growth_x
#print axioms ThermoBlowup.ClassicalNeumann.memLpX0
#print axioms ThermoBlowup.ClassicalNeumann.memLpX1
#print axioms ThermoBlowup.ClassicalNeumann.ibp_dilation
#print axioms ThermoBlowup.ClassicalNeumann.repr_dilH
#print axioms ThermoBlowup.ClassicalNeumann.memLpV
#print axioms ThermoBlowup.ClassicalNeumann.memLpT
#print axioms ThermoBlowup.ClassicalNeumann.ibp_symm
#print axioms ThermoBlowup.CommonHyp.conclusions
-- Theorem fuelcommonv4:resolvent for the constructed family
#print axioms ThermoBlowup.profE_nonneg
#print axioms ThermoBlowup.commonHyp_at
#print axioms ThermoBlowup.commonHyp_family
#print axioms ThermoBlowup.fuelcommonv4_family
-- Theorem fuelv4:theorem: the residue norm and its uniform bound; fuelcommonv4:resolvent with uniform constants
#print axioms ThermoBlowup.norm_commonProj_le
#print axioms ThermoBlowup.norm_commonProj
#print axioms ThermoBlowup.norm_toH_sq
#print axioms ThermoBlowup.norm_nullH_sq_le
#print axioms ThermoBlowup.norm_commonProj_profile_sq
#print axioms ThermoBlowup.resN_nonneg
#print axioms ThermoBlowup.residue_family
#print axioms ThermoBlowup.fuelcommonv4_family_uniform
-- Theorem fuelv4:theorem: compact resolvents and the Sturm comparison
#print axioms ThermoBlowup.one_re_ge
#print axioms ThermoBlowup.isCompactOperator_smulRight
#print axioms ThermoBlowup.isCompactOperator_gamTrunc
#print axioms ThermoBlowup.repr_gamTrunc
#print axioms ThermoBlowup.norm_resCoeff_one
#print axioms ThermoBlowup.norm_gamOne_sub_trunc
#print axioms ThermoBlowup.isCompactOperator_gamOne
#print axioms ThermoBlowup.isCompactOperator_of_domain
#print axioms ThermoBlowup.solve_smul
#print axioms ThermoBlowup.solve_op
#print axioms ThermoBlowup.FuelHyp.isCompactOperator_resolvent
#print axioms ThermoBlowup.isCompactOperator_commonProj
#print axioms ThermoBlowup.CommonHyp.isCompactOperator_regRes
#print axioms ThermoBlowup.CommonHyp.isCompactOperator_resolvent
#print axioms ThermoBlowup.tail_form
#print axioms ThermoBlowup.fuelOp_form_tail
#print axioms ThermoBlowup.fuelOp_sturm
#print axioms ThermoBlowup.fuelOp_sturm_ordered
-- The Hermite description of D(A_1): continuous representatives, derivatives, the flux formula
#print axioms ThermoBlowup.hasDerivAt_hSum
#print axioms ThermoBlowup.continuous_hSum
#print axioms ThermoBlowup.continuous_hSumD
#print axioms ThermoBlowup.memLp_hSum
#print axioms ThermoBlowup.memLp_hSumD
#print axioms ThermoBlowup.integral_sq_hSum
#print axioms ThermoBlowup.integral_sq_hSumD
#print axioms ThermoBlowup.abs_hSum_le
#print axioms ThermoBlowup.sum_Ico_le_tail
#print axioms ThermoBlowup.hSum_range_sub
#print axioms ThermoBlowup.tailB_tendsto
#print axioms ThermoBlowup.abs_hSum_sub_le
#print axioms ThermoBlowup.tendsto_hLim
#print axioms ThermoBlowup.abs_hLim_sub_le
#print axioms ThermoBlowup.continuousOn_hLim
#print axioms ThermoBlowup.abs_hLim_le
#print axioms ThermoBlowup.re_sq_le_norm_sq
#print axioms ThermoBlowup.im_sq_le_norm_sq
#print axioms ThermoBlowup.summable_cRe
#print axioms ThermoBlowup.summable_cIm
#print axioms ThermoBlowup.summable_cRe_form
#print axioms ThermoBlowup.summable_cIm_form
#print axioms ThermoBlowup.partial_sum_split
#print axioms ThermoBlowup.tendsto_partial_sum
#print axioms ThermoBlowup.continuousOn_ouRep
#print axioms ThermoBlowup.norm_ouRep_le
#print axioms ThermoBlowup.coeFn_partial_sum
#print axioms ThermoBlowup.ouRep_spec
#print axioms ThermoBlowup.SumBound.tail_tendsto
#print axioms ThermoBlowup.SumBound.sub_le
#print axioms ThermoBlowup.SumBound.tendsto_lim
#print axioms ThermoBlowup.SumBound.lim_sub_le
#print axioms ThermoBlowup.SumBound.tendstoUniformlyOn
#print axioms ThermoBlowup.SumBound.continuousOn_lim
#print axioms ThermoBlowup.hermDeriv2_zero
#print axioms ThermoBlowup.continuous_hermDeriv2'
#print axioms ThermoBlowup.memLp_hermDeriv2_real
#print axioms ThermoBlowup.integral_hermDeriv2_mul
#print axioms ThermoBlowup.hasDerivAt_hSumD
#print axioms ThermoBlowup.continuous_hSumD2
#print axioms ThermoBlowup.memLp_hSumD2
#print axioms ThermoBlowup.integral_sq_hSumD2
#print axioms ThermoBlowup.abs_hSumD_le
#print axioms ThermoBlowup.sumBound_hSumD
#print axioms ThermoBlowup.summable_domain_sq
#print axioms ThermoBlowup.summable_D2_le
#print axioms ThermoBlowup.mem_formDomain_of_ouDomain
#print axioms ThermoBlowup.sumBound_re
#print axioms ThermoBlowup.sumBound_im
#print axioms ThermoBlowup.partial_sumD_split
#print axioms ThermoBlowup.tendsto_partial_sumD
#print axioms ThermoBlowup.integral_ouW_hermFun
#print axioms ThermoBlowup.setIntegral_ouMeasure_Ioc
#print axioms ThermoBlowup.ouMeasure_Ioc_ne_top
#print axioms ThermoBlowup.integral_partial_ouGen
#print axioms ThermoBlowup.ouRep_domain
-- Theorem fuelv4:theorem: simplicity of the eigenvalues of the natural realization
#print axioms ThermoBlowup.zero_of_deriv_bound
#print axioms ThermoBlowup.flux_deriv_bound_ou
#print axioms ThermoBlowup.ouRep_lin
#print axioms ThermoBlowup.eigen_flux
#print axioms ThermoBlowup.eigen_deriv_bound
#print axioms ThermoBlowup.eigen_zero_of_zero
#print axioms ThermoBlowup.eigen_simple
#print axioms ThermoBlowup.eigen_no_jordan
#print axioms ThermoBlowup.FuelHyp.eigen_real_simple
-- Theorem fuelv4:theorem, Step 3: polynomial tails of the natural eigenfunctions
#print axioms ThermoBlowup.not_integrableOn_Ioi_of_ge
#print axioms ThermoBlowup.hasDerivAt_sq_of
#print axioms ThermoBlowup.ode_decay
#print axioms ThermoBlowup.nonneg_of_max_principle
#print axioms ThermoBlowup.cmpW_pos
#print axioms ThermoBlowup.hasDerivAt_cmpW
#print axioms ThermoBlowup.hasDerivAt_cmpW'
#print axioms ThermoBlowup.cmpW_mul_exp
#print axioms ThermoBlowup.tendsto_cmpW
#print axioms ThermoBlowup.exp_neg_sq_four_sq
#print axioms ThermoBlowup.ode_upper
#print axioms ThermoBlowup.ode_poly_bound
#print axioms ThermoBlowup.isFiniteMeasure_ouMeasure
#print axioms ThermoBlowup.integrableOn_ouW_smul
#print axioms ThermoBlowup.integral_ouGen_eq_zero
#print axioms ThermoBlowup.ouRep_backward_flux
#print axioms ThermoBlowup.integrableOn_ouW_comp_sq
#print axioms ThermoBlowup.gauss_poly_tail
#print axioms ThermoBlowup.hasDerivAt_ouW_inv
#print axioms ThermoBlowup.eigen_deriv2
#print axioms ThermoBlowup.eigen_comp_deriv2
#print axioms ThermoBlowup.comp_hasDerivAt
#print axioms ThermoBlowup.eigen_comp_poly
#print axioms ThermoBlowup.reCLM_ofReal_mul
#print axioms ThermoBlowup.imCLM_ofReal_mul
#print axioms ThermoBlowup.eigen_poly_bound
#print axioms ThermoBlowup.eigen_deriv_poly_bound
#print axioms ThermoBlowup.eigen_classical
#print axioms ThermoBlowup.commonOp_classical_eigen
#print axioms ThermoBlowup.natural_eigen_common
-- Theorem fuelv4:theorem, Step 4: equality of the spectra on X_nu and X, algebraic multiplicities
#print axioms ThermoBlowup.ouMeasure_anti
#print axioms ThermoBlowup.memLp_incl
#print axioms ThermoBlowup.incl_ae
#print axioms ThermoBlowup.ac_of_le
#print axioms ThermoBlowup.incl_add
#print axioms ThermoBlowup.incl_smul
#print axioms ThermoBlowup.incl_sub
#print axioms ThermoBlowup.incl_eq_zero
#print axioms ThermoBlowup.incl_injective
#print axioms ThermoBlowup.inner_incl_toLp
#print axioms ThermoBlowup.memLp_natImg
#print axioms ThermoBlowup.memLp_nullFun_of_growth
#print axioms ThermoBlowup.memLp_nullFun_natImg
#print axioms ThermoBlowup.inner_nullFun_commonOp_basis
#print axioms ThermoBlowup.inner_nullFun_commonOp
#print axioms ThermoBlowup.fuelOp_hermite
#print axioms ThermoBlowup.inner_incl_fuelOp_basis
#print axioms ThermoBlowup.hasSum_inner_fuelOp
#print axioms ThermoBlowup.adjoint_identity
#print axioms ThermoBlowup.FuelHyp.mem_of_adjoint
#print axioms ThermoBlowup.common_domain_incl
#print axioms ThermoBlowup.surj_of_compact_resolvent
#print axioms ThermoBlowup.commonOp_large_rightInv
#print axioms ThermoBlowup.commonOp_compact_rightInv
#print axioms ThermoBlowup.commonOp_bijective_iff
#print axioms ThermoBlowup.FuelHyp.bijective_iff
#print axioms ThermoBlowup.a_le_div
#print axioms ThermoBlowup.common_eigen_natural
#print axioms ThermoBlowup.natural_eigen_to_common
#print axioms ThermoBlowup.eigen_iff
#print axioms ThermoBlowup.common_eigen_simple
#print axioms ThermoBlowup.common_no_jordan
#print axioms ThermoBlowup.spectrum_eq
#print axioms ThermoBlowup.common_no_pole
#print axioms ThermoBlowup.FuelHyp.spectraConclusions
#print axioms ThermoBlowup.fuelv4_spectra
#print axioms ThermoBlowup.profile_data_at
#print axioms ThermoBlowup.fuelv4_spectra_family
-- Theorem fuelv4:theorem: the common pole decomposition with a holomorphic regular part on |z| < 2a - mu
#print axioms ThermoBlowup.solve_of_unit
#print axioms ThermoBlowup.not_hasEigenvalue_of
#print axioms ThermoBlowup.isUnit_of_not_eigen
#print axioms ThermoBlowup.differentiableAt_res
#print axioms ThermoBlowup.common_holomorphic_regular
#print axioms ThermoBlowup.fuelv4_common_holo_family
-- Corollary lowv4:coupled-spectrum, Lemma centralv4:pole-count: the coupled operator, compact resolvent, Schur correspondence
#print axioms ThermoBlowup.isCompactOperator_prodMap
#print axioms ThermoBlowup.blockOp_compact_rightInv
#print axioms ThermoBlowup.blockOp_surj
#print axioms ThermoBlowup.Mult.norm_op_le
#print axioms ThermoBlowup.Mult.op_ae
#print axioms ThermoBlowup.Mult.op_comp
#print axioms ThermoBlowup.Mult.op_smul
#print axioms ThermoBlowup.couplingOp_apply
#print axioms ThermoBlowup.norm_couplingOp_le
#print axioms ThermoBlowup.freeResolvent_compact
#print axioms ThermoBlowup.coupledOp_compact_rightInv
#print axioms ThermoBlowup.coupledOp_add
#print axioms ThermoBlowup.coupledOp_smul
#print axioms ThermoBlowup.coupledOp_bijective_iff
#print axioms ThermoBlowup.schurOp_apply
#print axioms ThermoBlowup.fuel_left_inverse
#print axioms ThermoBlowup.schur_of_eigen
#print axioms ThermoBlowup.eigen_of_schur
#print axioms ThermoBlowup.coupled_eigen_iff_schur
#print axioms ThermoBlowup.coupled_bijective_iff_schur
#print axioms ThermoBlowup.commonOp_resolvent_clm
#print axioms ThermoBlowup.isCompactOperator_freeResolvent
#print axioms ThermoBlowup.CoupledProfile.sr_sr
#print axioms ThermoBlowup.CoupledProfile.hβ
#print axioms ThermoBlowup.CoupledProfile.hγ
#print axioms ThermoBlowup.CoupledProfile.hρ
#print axioms ThermoBlowup.lowv4_coupled_spectrum
-- The thermal pole decomposition; scalar decompositions and bounds for the family (pocketv4:kernels, lowv4:kernels inputs)
#print axioms ThermoBlowup.tProjDiag_le
#print axioms ThermoBlowup.norm_thermProj_le
#print axioms ThermoBlowup.tRegDiag_le
#print axioms ThermoBlowup.norm_thermReg_le
#print axioms ThermoBlowup.repr_thermReg
#print axioms ThermoBlowup.repr_thermProj
#print axioms ThermoBlowup.freeResolvent_split
#print axioms ThermoBlowup.thermReg_identity
#print axioms ThermoBlowup.thermReg_comm
#print axioms ThermoBlowup.hasDerivAt_thermReg
#print axioms ThermoBlowup.pocketv4_scalar_family
#print axioms ThermoBlowup.ne_zero_of_le_norm
#print axioms ThermoBlowup.lowv4_scalar_bounds_family
#print axioms ThermoBlowup.coupledProfile_family
-- Lemma centralv4:pole-count: the block inverse (equation centralv4:blockinverse) and the AB/BA transfer
#print axioms ThermoBlowup.kOp_eq
#print axioms ThermoBlowup.schurOp_eq
#print axioms ThermoBlowup.kOp_inverse_of_schur
#print axioms ThermoBlowup.coupled_block_inverse
-- Proposition rc9:Qfree: growth, Neumann conditions and backward fluxes on D(L) = D(A1)^2
#print axioms ThermoBlowup.SumBound.abs_lim_le
#print axioms ThermoBlowup.ouRepD_growth
#print axioms ThermoBlowup.ouRep_growth
#print axioms ThermoBlowup.eqOn_Ici_of_ae
#print axioms ThermoBlowup.ouRep_incl
#print axioms ThermoBlowup.common_fuel_flux
#print axioms ThermoBlowup.rc9_Qfree_domain
-- Riesz projections and the reduced inverse: contour integrals of the resolvent, Fubini on the torus, idempotence, splitting, rank one, the coupled operator
#print axioms ThermoBlowup.clm_circleIntegral
#print axioms ThermoBlowup.continuous_torus
#print axioms ThermoBlowup.circleIntegrable_circleIntegral
#print axioms ThermoBlowup.circleIntegral_swap
#print axioms ThermoBlowup.circleIntegral_one
#print axioms ThermoBlowup.circleIntegral_inv_sub_out
#print axioms ThermoBlowup.circleIntegral_sub_inv_in
#print axioms ThermoBlowup.circleIntegral_sub_inv_out
#print axioms ThermoBlowup.circleIntegral_inv_sub_in
#print axioms ThermoBlowup.cInt_integrable
#print axioms ThermoBlowup.cInt_apply
#print axioms ThermoBlowup.cInt_smul
#print axioms ThermoBlowup.cInt_congr
#print axioms ThermoBlowup.cInt_zero
#print axioms ThermoBlowup.cInt_factor
#print axioms ThermoBlowup.cInt_mem_T
#print axioms ThermoBlowup.cInt_T_apply
#print axioms ThermoBlowup.cInt_comm
#print axioms ThermoBlowup.cInt_mul
#print axioms ThermoBlowup.cInt_const
#print axioms ThermoBlowup.cInt_annulus
#print axioms ThermoBlowup.exists_annulus
#print axioms ThermoBlowup.two_pi_I_ne
#print axioms ThermoBlowup.rieszP_mul_of_inside
#print axioms ThermoBlowup.rieszP_mul_of_outside
#print axioms ThermoBlowup.rieszP_mul_of_disjoint
#print axioms ThermoBlowup.rieszP_idem
#print axioms ThermoBlowup.rieszP_mem_T
#print axioms ThermoBlowup.rieszP_T_comm
#print axioms ThermoBlowup.rieszP_comm
#print axioms ThermoBlowup.rieszP_eigen_in
#print axioms ThermoBlowup.rieszP_eigen_out
#print axioms ThermoBlowup.rieszP_eq_zero
#print axioms ThermoBlowup.finiteDimensional_range_of_compact_idem
#print axioms ThermoBlowup.rieszP_compact
#print axioms ThermoBlowup.ne_zero_of_mem_sphere_zero
#print axioms ThermoBlowup.inv_continuousOn_sphere
#print axioms ThermoBlowup.circleIntegral_inv_center
#print axioms ThermoBlowup.circleIntegral_inv_mul_inv_sub
#print axioms ThermoBlowup.cInt_mul_const
#print axioms ThermoBlowup.redInv_T
#print axioms ThermoBlowup.redInv_T_apply
#print axioms ThermoBlowup.annulus_data
#print axioms ThermoBlowup.redInv_mul_rieszP
#print axioms ThermoBlowup.rieszP_mul_redInv
#print axioms ThermoBlowup.resFam_spec
#print axioms ThermoBlowup.riesz_package
#print axioms ThermoBlowup.redInv_package
#print axioms ThermoBlowup.exists_eigen_of_idem
#print axioms ThermoBlowup.rieszP_split
#print axioms ThermoBlowup.rieszP_T_rank_one
#print axioms ThermoBlowup.rieszP_eigen_iff
#print axioms ThermoBlowup.amp_reconstruction_contour
#print axioms ThermoBlowup.amp_eigen_projected
#print axioms ThermoBlowup.coupled_resolvent
#print axioms ThermoBlowup.coupled_riesz
#print axioms ThermoBlowup.coupled_amp_reconstruction
#print axioms ThermoBlowup.IsResolventOn.apply_T
#print axioms ThermoBlowup.IsResolventOn.identity
#print axioms ThermoBlowup.IsResolventOn.comm
#print axioms ThermoBlowup.IsResolventOn.factor
#print axioms ThermoBlowup.IsResolventOn.apply_eigen
-- Lemma ampparamv4:functional: eigenrows of rank-one Riesz projections and the uniqueness of the rank-one dual row
#print axioms ThermoBlowup.functional_resolvent
#print axioms ThermoBlowup.functional_rieszP
#print axioms ThermoBlowup.exists_row_of_rank_one
#print axioms ThermoBlowup.rank_one_dual_unique
#print axioms ThermoBlowup.rank_one_eigenrow
-- Proposition rc9:Qfree and the real-form identities: the Hermite quantities as actual weighted integrals
#print axioms ThermoBlowup.norm_toLp_sq
#print axioms ThermoBlowup.L2_limit
#print axioms ThermoBlowup.L2_limit_norm
#print axioms ThermoBlowup.dSum
#print axioms ThermoBlowup.memLp_dSum
#print axioms ThermoBlowup.integral_dSum_sq
#print axioms ThermoBlowup.ouRepD_L2
#print axioms ThermoBlowup.hermRatio
#print axioms ThermoBlowup.hermite_X_even
#print axioms ThermoBlowup.x_hermFun
#print axioms ThermoBlowup.xCoeff
#print axioms ThermoBlowup.trunc
#print axioms ThermoBlowup.x_partial_sum
#print axioms ThermoBlowup.hermC_succ
#print axioms ThermoBlowup.sqrt_mul_hermRatio
#print axioms ThermoBlowup.hermRatio_nonneg
#print axioms ThermoBlowup.hermRatio_le_one
#print axioms ThermoBlowup.norm_xCoeff_succ_sq
#print axioms ThermoBlowup.xCoeff_succ_norm
#print axioms ThermoBlowup.ouRep_moment_L2
#print axioms ThermoBlowup.norm_sq_eq_integral_ouRep
#print axioms ThermoBlowup.ouGen_realform
#print axioms ThermoBlowup.commonOp_realform_integral
#print axioms ThermoBlowup.commonOp_imag_integral
-- Lemma outerrowsv4:C1: classical thermal eigenfunctions and the outer boundedness argument
#print axioms ThermoBlowup.ouGen_flux_of_ae
#print axioms ThermoBlowup.ouGen_classical
#print axioms ThermoBlowup.coupled_thermal_classical
#print axioms ThermoBlowup.outer_bounded
-- The common fuel operator acts classically; classical eigenvectors of the coupled operator
#print axioms ThermoBlowup.hermite_X_deriv_even
#print axioms ThermoBlowup.x_hermDeriv_succ
#print axioms ThermoBlowup.dilCoeff
#print axioms ThermoBlowup.x_dSum
#print axioms ThermoBlowup.coeFn_hermite_sum
#print axioms ThermoBlowup.ae_eq_of_tendsto_Lp
#print axioms ThermoBlowup.norm_dilCoeff_sq_le
#print axioms ThermoBlowup.dilCoeff_sub
#print axioms ThermoBlowup.summable_nsq
#print axioms ThermoBlowup.memℓp_dilCoeff
#print axioms ThermoBlowup.dilOp
#print axioms ThermoBlowup.repr_dilOp
#print axioms ThermoBlowup.dilOp_ae
#print axioms ThermoBlowup.commonOp_eq_dil
#print axioms ThermoBlowup.commonOp_classical_ae
#print axioms ThermoBlowup.coupled_fuel_classical
-- Lemma outerrowsv4:C1: eigenvectors of the realized coupled operator are bounded beyond the reaction zone and lie in every Gaussian space
#print axioms ThermoBlowup.deriv_deriv_of_hasDerivAt
#print axioms ThermoBlowup.expSq_derivs
#print axioms ThermoBlowup.coupled_eigen_bounded
#print axioms ThermoBlowup.coupled_eigen_memLp
-- Lemma fimiv7:reduced: the Laurent decomposition of the resolvent at a simple pole
#print axioms ThermoBlowup.cauchyRes
#print axioms ThermoBlowup.cauchyRes_eq
#print axioms ThermoBlowup.differentiableAt_cauchyRes
#print axioms ThermoBlowup.cauchyRes_T
#print axioms ThermoBlowup.resolvent_sub_rieszP
#print axioms ThermoBlowup.rieszP_eigen_range
#print axioms ThermoBlowup.resolvent_laurent
#print axioms ThermoBlowup.regPart
#print axioms ThermoBlowup.regPart_bound
-- Lemma fimiv7:reduced: the regular part at a simple pole
#print axioms ThermoBlowup.regPart_spec
-- Lemmas ampparamv4:domain, uc8:exactODE, centralgraphv4:projections: first-order perturbation of a simple Riesz projection
#print axioms ThermoBlowup.contour_laurent_mul
#print axioms ThermoBlowup.only_eigen_of_disc
#print axioms ThermoBlowup.resolvent_eq_on_sphere
#print axioms ThermoBlowup.contour_RBR
#print axioms ThermoBlowup.relComp
#print axioms ThermoBlowup.resolvent_rebase
#print axioms ThermoBlowup.ld_eq
#print axioms ThermoBlowup.relComp_apply
#print axioms ThermoBlowup.contour_RLdR
#print axioms ThermoBlowup.pertRes
#print axioms ThermoBlowup.pert_diff
#print axioms ThermoBlowup.pert_isResolventOn
#print axioms ThermoBlowup.pert_open_diff
#print axioms ThermoBlowup.pertRes_continuousOn
#print axioms ThermoBlowup.pert_remainder
#print axioms ThermoBlowup.rieszP_pert_hasDerivAt
#print axioms ThermoBlowup.finrank_range_eq_of_idem
#print axioms ThermoBlowup.riesz_simple_branch
#print axioms ThermoBlowup.cauchyRes_T_left
#print axioms ThermoBlowup.pdot_commutation
#print axioms ThermoBlowup.cauchyRes_rieszP_zero
#print axioms ThermoBlowup.pdot_row_col
-- Lemma outerdiagv4:moments: the half-line Sobolev inequality for the actual conjugated domain functions
#print axioms ThermoBlowup.sq_le_four_mul_of_forall
#print axioms ThermoBlowup.sobolev_halfline
#print axioms ThermoBlowup.conjRep
#print axioms ThermoBlowup.conjRepD
#print axioms ThermoBlowup.norm_sqrtm_mul_sq
#print axioms ThermoBlowup.hasDerivAt_conjRep
#print axioms ThermoBlowup.memLp_ouRep
#print axioms ThermoBlowup.memLp_ouRepD_sub
#print axioms ThermoBlowup.integrableOn_conjRep_sq
#print axioms ThermoBlowup.integrableOn_conjRepD_sq
#print axioms ThermoBlowup.integral_conjRepD_sq
#print axioms ThermoBlowup.conjRep_sobolev
#print axioms ThermoBlowup.conjRep_sq_le
-- Lemma rc9:reg(c): C1 dependence of the Riesz projections and differentiability of the simple eigenvalue
#print axioms ThermoBlowup.pert_remainder_at
#print axioms ThermoBlowup.pdot_integrand_diff
#print axioms ThermoBlowup.inv_relComp_continuousOn
#print axioms ThermoBlowup.pdotInt
#print axioms ThermoBlowup.rieszP_pert_hasDerivAt_at
#print axioms ThermoBlowup.rieszP_pert_eventually_hasDerivAt
#print axioms ThermoBlowup.pdotInt_continuousAt
#print axioms ThermoBlowup.rieszP_pert_C1
#print axioms ThermoBlowup.rank_one_eigenvalue
#print axioms ThermoBlowup.eigenvalue_hasDerivAt
#print axioms ThermoBlowup.riesz_eigen_branch
-- Lemma ampparamv4:domain: the fixed-domain realization of the drift-varying coupled family
#print axioms ThermoBlowup.norm_two_a_n
#print axioms ThermoBlowup.norm_sq_ouGen
#print axioms ThermoBlowup.norm_sq_dilOp_le
#print axioms ThermoBlowup.norm_dilOp_le
#print axioms ThermoBlowup.dilOp_add
#print axioms ThermoBlowup.dilOp_smul
#print axioms ThermoBlowup.ouGen_comp_bounded
#print axioms ThermoBlowup.dilOp_comp_bounded
#print axioms ThermoBlowup.dilProd
#print axioms ThermoBlowup.dilProd_comp_bounded
#print axioms ThermoBlowup.driftFamily
#print axioms ThermoBlowup.drift_family_branch
-- Lemma pinmodesv4:F0, rc9:reg(b): L2-valued parameter families by dominated convergence
#print axioms ThermoBlowup.norm_toLp_eq_sqrt
#print axioms ThermoBlowup.lp_hasDerivAt_of_dominated
#print axioms ThermoBlowup.lp_continuousAt_of_dominated
#print axioms ThermoBlowup.lp_C1_of_dominated
-- Lemma pinmodesv4:F0 for the constructed family: differentiability of the fuel column in the fixed Gaussian space
#print axioms ThermoBlowup.F0_pointwise_bounds
#print axioms ThermoBlowup.integrable_ouMeasure_of_integrableOn
#print axioms ThermoBlowup.integrable_poly4_ouMeasure
#print axioms ThermoBlowup.fixed_space_deriv_abstract
#print axioms ThermoBlowup.F0_fixed_space_deriv
-- Lemma highv4:inverse for the realized coupled operator: rotated coercivity, invertibility, energy and mixed bounds; the conjugated form identity
#print axioms ThermoBlowup.high_rotation
#print axioms ThermoBlowup.inner_neg_ouGen_self
#print axioms ThermoBlowup.commonOp_imag_le
#print axioms ThermoBlowup.formNormSq_nonneg'
#print axioms ThermoBlowup.inner_self_ofReal
#print axioms ThermoBlowup.norm_inner_mult_le
#print axioms ThermoBlowup.coupled_high_apriori_comp
#print axioms ThermoBlowup.coupled_high_bound
#print axioms ThermoBlowup.coupled_high_bounds
#print axioms ThermoBlowup.coupled_high_inverse
#print axioms ThermoBlowup.conj_pointwise
#print axioms ThermoBlowup.integral_conjRepD_sq_eq
#print axioms ThermoBlowup.integral_conjRepD_sq_le
#print axioms ThermoBlowup.conjRep_pow_four_le
#print axioms ThermoBlowup.coupled_high_mixed
-- Proposition rc9:chart (b), (d), (e): maximal solutions of locally Lipschitz ODEs, continuation criterion, stability, open domain and continuous dependence
#print axioms ThermoBlowup.picard_exists_mem
#print axioms ThermoBlowup.locallyLipschitzOn_of_contDiffOn
#print axioms ThermoBlowup.IsSolIcc
#print axioms ThermoBlowup.IsSolIcc.continuousOn
#print axioms ThermoBlowup.IsSolIcc.mono
#print axioms ThermoBlowup.IsSolIcc.congr
#print axioms ThermoBlowup.IsSolIcc.hasDerivWithinAt_Ici
#print axioms ThermoBlowup.IsSolIcc.hasDerivAt
#print axioms ThermoBlowup.IsSolIcc.unique
#print axioms ThermoBlowup.IsSolIcc.glue
#print axioms ThermoBlowup.local_exists_unif
#print axioms ThermoBlowup.ode_maximal
#print axioms ThermoBlowup.exists_dist_le_of_mem_cthickening
#print axioms ThermoBlowup.gronwallBound_le_exp
#print axioms ThermoBlowup.flow_stability
#print axioms ThermoBlowup.ode_param_flow
-- Lemma hottempgradv5:localheat: the differentiated heat formula with a divergence source, the off-diagonal kernel bound, the localization by the cutoff and the unit gradient estimate on a strip
#print axioms ThermoBlowup.abs_heatKernelXX_le_offdiag
#print axioms ThermoBlowup.heatSG_lipschitz
#print axioms ThermoBlowup.heatSGx_lipschitz_offdiag
#print axioms ThermoBlowup.integral_inv_sqrt_sub
#print axioms ThermoBlowup.intervalIntegrable_inv_sqrt_sub
#print axioms ThermoBlowup.heat_duhamel_lipschitz
#print axioms ThermoBlowup.heat_gradient_center
#print axioms ThermoBlowup.cutoffR_eventually_one
#print axioms ThermoBlowup.cutoffR_deriv_eq_zero_inner
#print axioms ThermoBlowup.continuous_cut_mul
#print axioms ThermoBlowup.continuousOn_cut_mul
#print axioms ThermoBlowup.HeatStrip
#print axioms ThermoBlowup.heat_strip_gradient
-- Lemma hottempgradv5:localheat, equation hottempgradv5:affineunit: the affine characteristic, the time change and the unit estimate for the drift equation
#print axioms ThermoBlowup.time_change
#print axioms ThermoBlowup.char_coeffs
#print axioms ThermoBlowup.hasFDerivAt_uncurry_of_partials
#print axioms ThermoBlowup.uncurry_comp_hasDerivAt
#print axioms ThermoBlowup.exp_bounds_small
#print axioms ThermoBlowup.DriftStrip
#print axioms ThermoBlowup.drift_strip_gradient
-- Lemma hottempgradv5:localheat, equation hottempgradv5:localestimate: the rescaled local gradient estimate
#print axioms ThermoBlowup.DriftCyl
#print axioms ThermoBlowup.drift_local_gradient
-- Proposition rc9:chart (b), (d) for the constrained chart system: the implicit-function reduction of the gauge constraint
#print axioms ThermoBlowup.dPhase
#print axioms ThermoBlowup.hasDerivAt_phase
#print axioms ThermoBlowup.phase_strictMonoOn
#print axioms ThermoBlowup.solvSet
#print axioms ThermoBlowup.phaseOf
#print axioms ThermoBlowup.constraint_graph
#print axioms ThermoBlowup.constraint_contDiff
#print axioms ThermoBlowup.IsChartTraj
#print axioms ThermoBlowup.reducedField
#print axioms ThermoBlowup.chart_iff_reduced
#print axioms ThermoBlowup.chart_maximal
-- Proposition rc9:chart (e) for the parametrized constrained chart system
#print axioms ThermoBlowup.param_constraint
#print axioms ThermoBlowup.chart_param_flow
-- Kernel rows of the conjugated resolvents (pocketv4:kernels, lowv4:kernels, greenV4:scalar)
#print axioms ThermoBlowup.ouRep_add_of_mem
#print axioms ThermoBlowup.ouRep_smul_of_mem
#print axioms ThermoBlowup.conjRep_add_of_mem
#print axioms ThermoBlowup.formNormSq_smul
#print axioms ThermoBlowup.riesz_row
#print axioms ThermoBlowup.point_kernel_row
#print axioms ThermoBlowup.kernel_row
#print axioms ThermoBlowup.formNormSq_freeResolvent_le
#print axioms ThermoBlowup.freeResolvent_kernel_row
#print axioms ThermoBlowup.adjoint_freeResolvent
#print axioms ThermoBlowup.freeResolvent_kernel_col
#print axioms ThermoBlowup.commonOp_coercive
#print axioms ThermoBlowup.CommonHyp.regRes_energy
#print axioms ThermoBlowup.CommonHyp.regRes_kernel_row
#print axioms ThermoBlowup.CommonHyp.formNormSq_F_le
#print axioms ThermoBlowup.CommonHyp.formNormSq_proj_le
#print axioms ThermoBlowup.CommonHyp.fuel_kernel_row
#print axioms ThermoBlowup.commonOp_green_bound
#print axioms ThermoBlowup.commonOp_green_inv_bounds
#print axioms ThermoBlowup.commonOp_green_inverse
#print axioms ThermoBlowup.green_fuel_kernel_row
#print axioms ThermoBlowup.high_kernel_rows
-- The adjoint fuel operator and the kernel columns (pocketv4:kernels, lowv4:kernels, greenV4:scalar)
#print axioms ThermoBlowup.lp_apply_eq_inner
#print axioms ThermoBlowup.thetaShift_adjoint_apply
#print axioms ThermoBlowup.lamAdj_apply
#print axioms ThermoBlowup.isUnit_lamAdj
#print axioms ThermoBlowup.lamAdj_weighted
#print axioms ThermoBlowup.adjoint_mem_ouDomain
#print axioms ThermoBlowup.adjoint_form
#print axioms ThermoBlowup.energy_algebra
#print axioms ThermoBlowup.green_algebra
#print axioms ThermoBlowup.commonProj_adjoint_apply
#print axioms ThermoBlowup.commonOp_sub
#print axioms ThermoBlowup.CommonHyp.regRes_left
#print axioms ThermoBlowup.CommonHyp.regRes_adjoint_rel
#print axioms ThermoBlowup.CommonHyp.adjoint_regRes_mem
#print axioms ThermoBlowup.CommonHyp.adjoint_regRes_energy
#print axioms ThermoBlowup.CommonHyp.regRes_kernel_col
#print axioms ThermoBlowup.CommonHyp.hvec_mem
#print axioms ThermoBlowup.CommonHyp.formNormSq_hvec_le
#print axioms ThermoBlowup.CommonHyp.fuel_kernel_col
#print axioms ThermoBlowup.commonOp_green_core
#print axioms ThermoBlowup.green_left_inverse
#print axioms ThermoBlowup.green_fuel_kernel_col
-- Point values of the conjugated scalar kernels (greenV4:scalar, lowv4:kernels, pocketv4:kernels)
#print axioms ThermoBlowup.hTrunc_mem
#print axioms ThermoBlowup.norm_hTrunc_le
#print axioms ThermoBlowup.formNormSq_hTrunc_le
#print axioms ThermoBlowup.ouRep_hTrunc
#print axioms ThermoBlowup.conjRep_pow_four_le_form
#print axioms ThermoBlowup.conjRep_continuousOn
#print axioms ThermoBlowup.inner_eq_integral_conjRep
#print axioms ThermoBlowup.dual_column_energy
#print axioms ThermoBlowup.point_arith
#print axioms ThermoBlowup.add_mem_formDomain
#print axioms ThermoBlowup.column_transfer
#print axioms ThermoBlowup.green_adjoint_dual
#print axioms ThermoBlowup.green_fuel_point_kernel
#print axioms ThermoBlowup.green_thermal_dual
#print axioms ThermoBlowup.green_thermal_point_kernel
#print axioms ThermoBlowup.conjRep_smul_of_mem
#print axioms ThermoBlowup.freeResolvent_identity
#print axioms ThermoBlowup.thermal_point_kernel
#print axioms ThermoBlowup.CommonHyp.fullInv_spec
#print axioms ThermoBlowup.CommonHyp.fullInv_adjoint_mem
#print axioms ThermoBlowup.CommonHyp.fuel_point_kernel
-- The scalar bracket kernel and the local thermal kernel (greenV4:bracket, pocketv4:kernels)
#print axioms ThermoBlowup.norm_mulOp_apply_le
#print axioms ThermoBlowup.conjRep_sub_of_mem
#print axioms ThermoBlowup.green_bracket_kernel
#print axioms ThermoBlowup.thermReg_mem_ouDomain
#print axioms ThermoBlowup.formNormSq_thermReg_le
#print axioms ThermoBlowup.adjoint_thermReg
#print axioms ThermoBlowup.thermReg_kernel_row
#print axioms ThermoBlowup.thermReg_kernel_col
#print axioms ThermoBlowup.thermProj_apply
#print axioms ThermoBlowup.adjoint_thermProj
#print axioms ThermoBlowup.ouRep_hermiteBasis_zero
#print axioms ThermoBlowup.conjRep_hermiteBasis_zero
#print axioms ThermoBlowup.thermProj_column
#print axioms ThermoBlowup.thermal_local_kernel
-- The coupled resolvent on the ordinary large-frequency region (fasttransferv4:ordinary)
#print axioms ThermoBlowup.elimSol_mem
#print axioms ThermoBlowup.elim_solves
#print axioms ThermoBlowup.elim_injective
#print axioms ThermoBlowup.elim_bound
#print axioms ThermoBlowup.frameB_eq
#print axioms ThermoBlowup.CoupledProfile.Vm_op
#print axioms ThermoBlowup.bracket_frame
#print axioms ThermoBlowup.fast_ordinary_resolvent
-- The exterior Birman-Schwinger bound (innerfinitev4:contours, fasttransferv4)
#print axioms ThermoBlowup.ae_restrict_of_ae_ouMeasure
#print axioms ThermoBlowup.conj_sq_integral
#print axioms ThermoBlowup.sr_l1_bound
#print axioms ThermoBlowup.schur_norm_kernel
#print axioms ThermoBlowup.le_root4
#print axioms ThermoBlowup.le_root8
#print axioms ThermoBlowup.neumann_inverse
#print axioms ThermoBlowup.green_schur_bound
#print axioms ThermoBlowup.exterior_resolvent
-- Spectral derivatives of the high-sector point values (highv4:filtered)
#print axioms ThermoBlowup.smul_mem_formDomain
#print axioms ThermoBlowup.point_hasDerivAt
#print axioms ThermoBlowup.point_iteratedDeriv_le
#print axioms ThermoBlowup.isOpen_highSector
#print axioms ThermoBlowup.axis_ball_subset
#print axioms ThermoBlowup.high_point_iteratedDeriv_le
-- Joint continuity of the conjugated kernels (greenV4:scalar)
#print axioms ThermoBlowup.conjRepD_continuousOn
#print axioms ThermoBlowup.conjRep_holder
#print axioms ThermoBlowup.conjRep_holder_form
#print axioms ThermoBlowup.conjRep_holder_abs
#print axioms ThermoBlowup.dual_energy_of_bound
#print axioms ThermoBlowup.dual_norm_bounds
#print axioms ThermoBlowup.column_difference
#print axioms ThermoBlowup.kernel_joint_holder
#print axioms ThermoBlowup.kernel_continuousOn
#print axioms ThermoBlowup.green_thermal_kernel_continuous
#print axioms ThermoBlowup.green_fuel_kernel_continuous
-- The conditional dyadic inversion lemma (v3:dyadic-lemma, v3:scaled-band, v3:shift-identity)
#print axioms ThermoBlowup.Dyadic.chi_smooth
#print axioms ThermoBlowup.Dyadic.sum_part
#print axioms ThermoBlowup.Dyadic.part_nonneg
#print axioms ThermoBlowup.Dyadic.exists_mem_band
#print axioms ThermoBlowup.Dyadic.mem_band_of_part_ne_zero
#print axioms ThermoBlowup.Dyadic.hasDerivAt_bandFn
#print axioms ThermoBlowup.Dyadic.hasDerivAt_bandFn1
#print axioms ThermoBlowup.Dyadic.ibp_exp
#print axioms ThermoBlowup.Dyadic.integrable_profile
#print axioms ThermoBlowup.Dyadic.integral_profile
#print axioms ThermoBlowup.Dyadic.LineHyp.bandInv_bound
#print axioms ThermoBlowup.Dyadic.integrable_tsum_of_summable
#print axioms ThermoBlowup.Dyadic.integral_norm_tsum_le
#print axioms ThermoBlowup.Dyadic.LineHyp.integrable_Kline
#print axioms ThermoBlowup.Dyadic.LineHyp.integral_norm_Kline_le
#print axioms ThermoBlowup.Dyadic.LineHyp.Kline_pointwise
#print axioms ThermoBlowup.Dyadic.LineHyp.band_laplace_pos
#print axioms ThermoBlowup.Dyadic.LineHyp.band_laplace_neg
#print axioms ThermoBlowup.Dyadic.LineHyp.integrable_weighted
#print axioms ThermoBlowup.Dyadic.LineHyp.sum_resolvent_band
#print axioms ThermoBlowup.Dyadic.LineHyp.tendsto_cutoff_integral
#print axioms ThermoBlowup.Dyadic.LineHyp.laplace_Kline_pos
#print axioms ThermoBlowup.Dyadic.LineHyp.laplace_Kline_neg
#print axioms ThermoBlowup.Dyadic.inv_add_inv_conj
#print axioms ThermoBlowup.Dyadic.integral_poisson
#print axioms ThermoBlowup.Dyadic.tendsto_poisson
#print axioms ThermoBlowup.Dyadic.strip_cauchy
#print axioms ThermoBlowup.Dyadic.band_inversion
#print axioms ThermoBlowup.Dyadic.dyadic_inversion
#print axioms ThermoBlowup.Dyadic.bounded_of_decay
-- The derivative band inversion (driftkernelv4:theorem)
#print axioms ThermoBlowup.Dyadic.derivative_band_inversion
-- Differentiating the pin under the integral (pinparamv4:row)
#print axioms ThermoBlowup.pin_raw_deriv
#print axioms ThermoBlowup.pin_normalized_integral_deriv
-- The root count by the argument principle (lowv4:theorem)
#print axioms ThermoBlowup.rouche_logDeriv
#print axioms ThermoBlowup.integral_logDeriv_eq_zero
#print axioms ThermoBlowup.integral_logDeriv_quadratic
#print axioms ThermoBlowup.exists_zero_near_quadratic
#print axioms ThermoBlowup.eq_of_deriv_near
#print axioms ThermoBlowup.norm_deriv_sub_le
#print axioms ThermoBlowup.frame_root_local
#print axioms ThermoBlowup.frame_root_count
#print axioms ThermoBlowup.frame_roots_real
-- The scalar reduction of the characteristic values (lowv4:theorem)
#print axioms ThermoBlowup.isUnit_one_sub_rankOne_iff
#print axioms ThermoBlowup.isUnit_sub_rankOne_iff
#print axioms ThermoBlowup.charValue_iff
#print axioms ThermoBlowup.charScalar_differentiableOn
#print axioms ThermoBlowup.charScalar_close
#print axioms ThermoBlowup.frame_charValues
-- The hot piece of Theorem directv4:thm:B(a)
#print axioms ThermoBlowup.integral_exp_decay_Icc_le
#print axioms ThermoBlowup.thmB_hot_piece
#print axioms ThermoBlowup.thmB_hot_piece_scaled
-- The scalar Kato inequality as a comparison principle (centralenvv4:hot)
#print axioms ThermoBlowup.complex_interval_comparison
#print axioms ThermoBlowup.complex_interval_comparison_real
-- Differentiating a moving Gaussian norm (weakgaugev4:theorem)
#print axioms ThermoBlowup.one_add_pow_le
#print axioms ThermoBlowup.integrableOn_poly_gauss
#print axioms ThermoBlowup.gaussNormSq_hasDerivAt
#print axioms ThermoBlowup.gauss_integrand_bound
#print axioms ThermoBlowup.gaussNormSq_deriv_continuousAt
#print axioms ThermoBlowup.gaussNormalized_hasDerivAt
-- The weighted Mills estimate (geomprepv4:theorem)
#print axioms ThermoBlowup.one_add_pow_mul_exp_neg_half_le
#print axioms ThermoBlowup.weighted_mills_pointwise
#print axioms ThermoBlowup.weighted_mills
#print axioms ThermoBlowup.weighted_mills_mul_x
-- The exact raw cold equations from the physical system (coldtrajv5:raw)
#print axioms ThermoBlowup.rescale_chain_rule
#print axioms ThermoBlowup.rescale_space_deriv
#print axioms ThermoBlowup.rescaled_fuel_equation
#print axioms ThermoBlowup.rescaled_u_equation
#print axioms ThermoBlowup.chart_rate
#print axioms ThermoBlowup.rescaled_v_equation
#print axioms ThermoBlowup.reaction_remainder_eq
-- The derivatives of the flattened exterior barrier (hotflatv5:theorem)
#print axioms ThermoBlowup.hotflat_time_derivative
#print axioms ThermoBlowup.second_chain_rule
#print axioms ThermoBlowup.hotflat_time_lower
#print axioms ThermoBlowup.hotflat_supersolution
-- The exact material identity of the hot fuel barrier (hotfuelv5:material)
#print axioms ThermoBlowup.characteristic_hasDerivAt
#print axioms ThermoBlowup.hot_material_identity
#print axioms ThermoBlowup.hot_barrier_material
-- The lower barrier and the boundary data of the hot value comparison (hottempv5:theorem)
#print axioms ThermoBlowup.hasDerivAt_sqrt_div_left
#print axioms ThermoBlowup.hasDerivAt_sqrt_div_right
#print axioms ThermoBlowup.theta_derivs
#print axioms ThermoBlowup.psi_derivs
#print axioms ThermoBlowup.minus_residual
#print axioms ThermoBlowup.minus_residual_fun
#print axioms ThermoBlowup.minus_residual_upper
#print axioms ThermoBlowup.hot_inner_boundary
#print axioms ThermoBlowup.hot_outer_lower
-- The strip absorption and the waiting time (hotstripv5:absorption, hotstripv5:smalltrace)
#print axioms ThermoBlowup.QB_nonneg_of_phys
#print axioms ThermoBlowup.strip_absorption
#print axioms ThermoBlowup.log_slow_ratio
#print axioms ThermoBlowup.waiting_time_reached
-- Differentiating an integral with a moving endpoint
#print axioms ThermoBlowup.hasDerivAt_mul_of_eq_zero
#print axioms ThermoBlowup.exists_bound_rect
#print axioms ThermoBlowup.moving_piece_hasDerivAt
#print axioms ThermoBlowup.moving_integral_hasDerivAt
-- Weighted L1 decay of positive gradient solutions (coldgradv5:theorem)
#print axioms ThermoBlowup.deriv_nonpos_of_right_zero
#print axioms ThermoBlowup.deriv_nonneg_of_left_zero
#print axioms ThermoBlowup.coldWeight_hasDerivAt_x
#print axioms ThermoBlowup.coldWeight_hasDerivAt_xx
#print axioms ThermoBlowup.coldWeight_hasDerivAt_s
#print axioms ThermoBlowup.coldWeight_continuous_x
#print axioms ThermoBlowup.coldWeight_continuous
#print axioms ThermoBlowup.cold_pointwise_identity
#print axioms ThermoBlowup.cold_weighted_ibp
#print axioms ThermoBlowup.cold_gradient_L1_decay
-- Weighted L1 contraction for signed gradient solutions (coldgradv5:theorem)
#print axioms ThermoBlowup.smoothAbs_hasDerivAt
#print axioms ThermoBlowup.smoothAbsD_hasDerivAt
#print axioms ThermoBlowup.smoothAbs_continuous
#print axioms ThermoBlowup.smoothAbsD_continuous
#print axioms ThermoBlowup.smoothAbsDD_continuous
#print axioms ThermoBlowup.smoothAbs_zero
#print axioms ThermoBlowup.smoothAbsD_zero
#print axioms ThermoBlowup.smoothAbsDD_nonneg
#print axioms ThermoBlowup.smoothAbs_nonneg
#print axioms ThermoBlowup.smoothAbs_le_abs
#print axioms ThermoBlowup.abs_le_smoothAbs_add
#print axioms ThermoBlowup.smoothAbs_euler
#print axioms ThermoBlowup.cold_signed_pointwise
#print axioms ThermoBlowup.cold_signed_integral_bound
#print axioms ThermoBlowup.cold_signed_ibp
#print axioms ThermoBlowup.cold_signed_L1_decay
-- Weighted supremum decay of the gradient evolution (coldgradv5:theorem)
#print axioms ThermoBlowup.cold_weighted_field_identity
#print axioms ThermoBlowup.cold_weighted_field_equation
#print axioms ThermoBlowup.cold_weighted_sup_decay
-- The hot cooperative envelope of the outer columns (outerdiagv4:moments)
#print axioms ThermoBlowup.coop_envelope_halfline
#print axioms ThermoBlowup.p0_hasDerivAt
#print axioms ThermoBlowup.p0d_hasDerivAt
#print axioms ThermoBlowup.hot_barrier_B1
#print axioms ThermoBlowup.outer_hot_envelope
-- The undifferentiated hot forcing bound (hottempgradv5:forcing)
#print axioms ThermoBlowup.hot_H_bound
#print axioms ThermoBlowup.hot_forcing_H_bound
-- The cone property of the even logarithmic derivatives (largeinterv4:cold)
#print axioms ThermoBlowup.cone_sector_re
#print axioms ThermoBlowup.cone_identity
#print axioms ThermoBlowup.cone_nonvanishing
#print axioms ThermoBlowup.cone_logDeriv
-- Zero-freeness of the even outer solutions (outv4:theorem)
#print axioms ThermoBlowup.outer_even_nonvanishing
-- Tools for the complex Riccati bootstrap (outv4:theorem, nativesectorv4:robin, largeinterv4:cold)
#print axioms ThermoBlowup.normSq_hasDerivAt_of_linear
#print axioms ThermoBlowup.vc_bound
#print axioms ThermoBlowup.first_exit_bootstrap
-- The even-root estimate (nativesectorv4:even-root, outv4:theorem)
#print axioms ThermoBlowup.sector_sum
#print axioms ThermoBlowup.sqrt_sector
#print axioms ThermoBlowup.mem_slitPlane_of_sector
#print axioms ThermoBlowup.sector_not_nonpos
#print axioms ThermoBlowup.rootW_sector
#print axioms ThermoBlowup.rootW_ne_zero
#print axioms ThermoBlowup.rootQ_facts
#print axioms ThermoBlowup.rootQ_norm_lower
#print axioms ThermoBlowup.rootQ_hasDerivAt
#print axioms ThermoBlowup.rootQ_continuous
#print axioms ThermoBlowup.rootV_quadratic
#print axioms ThermoBlowup.rootV_hasDerivAt
#print axioms ThermoBlowup.rootV_norm_le
#print axioms ThermoBlowup.rootQ_ne_zero
#print axioms ThermoBlowup.rootV_continuous
#print axioms ThermoBlowup.rootQ_norm_sq_zero
#print axioms ThermoBlowup.rootPhase_hasDerivAt
#print axioms ThermoBlowup.riccati_error_algebra
#print axioms ThermoBlowup.riccati_error_hasDerivAt
#print axioms ThermoBlowup.riccati_factor_hasDerivAt
#print axioms ThermoBlowup.riccati_even_step
#print axioms ThermoBlowup.riccati_close
#print axioms ThermoBlowup.riccati_even_root
#print axioms ThermoBlowup.riccati_even_size
#print axioms ThermoBlowup.riccati_even_growth
-- The cold Riccati estimates (largeinterv4:cold, nativesectorv4:robin)
#print axioms ThermoBlowup.lam_shift_bounds
#print axioms ThermoBlowup.strip_lambda_sector
#print axioms ThermoBlowup.fixed_lambda_sector
#print axioms ThermoBlowup.cold_strip_bootstrap
#print axioms ThermoBlowup.native_cold_size
#print axioms ThermoBlowup.native_cold_growth
#print axioms ThermoBlowup.sqrt_alignment
#print axioms ThermoBlowup.robin_c0_bound
#print axioms ThermoBlowup.native_robin_bound
-- Variable-sign variation of constants and the cold perturbation (largeinterv4:cold-error, nativesectorv4:cold-perturbation)
#print axioms ThermoBlowup.factor_ratio
#print axioms ThermoBlowup.vc_of_ratio
#print axioms ThermoBlowup.vc_bound_neg
#print axioms ThermoBlowup.factor_ratio_two
#print axioms ThermoBlowup.vc_bound_two
#print axioms ThermoBlowup.riccati_logDeriv_hasDerivAt
#print axioms ThermoBlowup.riccati_difference_hasDerivAt
#print axioms ThermoBlowup.pair_factor_hasDerivAt
#print axioms ThermoBlowup.ratio_integral_bound
#print axioms ThermoBlowup.EvenSol.cone_form
#print axioms ThermoBlowup.EvenSol.re_lower
#print axioms ThermoBlowup.exp_decay_integral_le
#print axioms ThermoBlowup.cold_strip_difference
#print axioms ThermoBlowup.cold_strip_iota
#print axioms ThermoBlowup.native_logDeriv_bounds
#print axioms ThermoBlowup.native_cold_difference
#print axioms ThermoBlowup.native_cold_iota
-- The restarted even-root estimate and the numerator of c_out (outv4:theorem)
#print axioms ThermoBlowup.rootQ_norm_ge
#print axioms ThermoBlowup.rootQ_norm_sq_le
#print axioms ThermoBlowup.rootV_norm_rational
#print axioms ThermoBlowup.riccati_omega_lower
#print axioms ThermoBlowup.riccati_even_restart
#print axioms ThermoBlowup.rootV_shift
#print axioms ThermoBlowup.Delta_norm_lower
#print axioms ThermoBlowup.numerator_numeric
#print axioms ThermoBlowup.restart_exp_piece
#print axioms ThermoBlowup.restart_poly_piece
#print axioms ThermoBlowup.outer_Q_upper
#print axioms ThermoBlowup.outer_Q_lower
#print axioms ThermoBlowup.outer_q_lower
#print axioms ThermoBlowup.outer_numerator_error
-- The recessive outer solution, the denominator and the bounds on c_out (outv4:theorem)
#print axioms ThermoBlowup.recessive_nonvanishing
#print axioms ThermoBlowup.factor_ratio_gauss
#print axioms ThermoBlowup.mills_finite
#print axioms ThermoBlowup.vc_backward_gauss
#print axioms ThermoBlowup.rootVm_quadratic
#print axioms ThermoBlowup.rootVm_hasDerivAt
#print axioms ThermoBlowup.rootVm_continuous
#print axioms ThermoBlowup.rootQ_ge_half
#print axioms ThermoBlowup.rootVm_norm_le
#print axioms ThermoBlowup.recessive_error_hasDerivAt
#print axioms ThermoBlowup.rootPsi_hasDerivAt
#print axioms ThermoBlowup.recessive_factor_hasDerivAt
#print axioms ThermoBlowup.recessive_step
#print axioms ThermoBlowup.recessive_error_bound
#print axioms ThermoBlowup.mul_exp_neg_div48_le
#print axioms ThermoBlowup.mul_le_cube_half
#print axioms ThermoBlowup.even_error_one_bounded
#print axioms ThermoBlowup.Delta_norm_upper
#print axioms ThermoBlowup.outer_denominator_error
#print axioms ThermoBlowup.outer_cout_bounds
-- The Riccati bounds on the drift transition (burntransitionv4:scalar, transv4:theorem)
#print axioms ThermoBlowup.transition_lambda_sector
#print axioms ThermoBlowup.transition_logDeriv_bounds
#print axioms ThermoBlowup.transition_product_rate
#print axioms ThermoBlowup.transition_robin
-- Sector forms of the outer coefficient bounds (outv4:theorem, sectorcoupledv4:outer)
#print axioms ThermoBlowup.outer_numerator_error_sec
#print axioms ThermoBlowup.outer_cout_bounds_sec
#print axioms ThermoBlowup.sector_lam_facts
#print axioms ThermoBlowup.sector_cout_bounds
#print axioms ThermoBlowup.rootVm_norm_le'
#print axioms ThermoBlowup.rootQ_norm_le_sector
#print axioms ThermoBlowup.sector_V_bound
#print axioms ThermoBlowup.sector_e1_bound
#print axioms ThermoBlowup.sector_outer_logderivs
-- The Riccati estimates near x = 1 above the squared drift scale (largeinterv4:lower)
#print axioms ThermoBlowup.strip_in_sector
#print axioms ThermoBlowup.sector_e_bound
#print axioms ThermoBlowup.sector_robin_real
-- Construction of the recessive solution (outv4:theorem, outv4:recessive-integral)
#print axioms ThermoBlowup.tendsto_lin_shift
#print axioms ThermoBlowup.integral_exp_shift
#print axioms ThermoBlowup.integral_lin_exp_shift
#print axioms ThermoBlowup.recExt_continuous
#print axioms ThermoBlowup.recF_norm_le
#print axioms ThermoBlowup.recPhi_hasDerivAt
#print axioms ThermoBlowup.recPhi_re_lower
#print axioms ThermoBlowup.norm_cexp_sub_cexp_le
#print axioms ThermoBlowup.recT_integrand_bound
#print axioms ThermoBlowup.recT_integrable
#print axioms ThermoBlowup.recT_norm_le
#print axioms ThermoBlowup.recT_lipschitz
#print axioms ThermoBlowup.recT_eq_ftc
#print axioms ThermoBlowup.recFtc_hasDerivAt
#print axioms ThermoBlowup.recTb_norm_le
#print axioms ThermoBlowup.recessive_error_exists
#print axioms ThermoBlowup.taylorExt_hasDerivAt
#print axioms ThermoBlowup.recessive_exists
-- Existence of the even solutions; outv4:theorem and sectorcoupledv4:outer without solution hypotheses
#print axioms ThermoBlowup.evenField_norm_le
#print axioms ThermoBlowup.evenField_lipField
#print axioms ThermoBlowup.even_solution_exists
#print axioms ThermoBlowup.EvenSol.exists
#print axioms ThermoBlowup.even_solution_exists'
#print axioms ThermoBlowup.outer_cout_exists
#print axioms ThermoBlowup.sector_cout_exists
#print axioms ThermoBlowup.sector_outer_exists
-- Power-series solutions of d g'' + a x g' = c g, entire in c
#print axioms ThermoBlowup.serCoef_norm_le
#print axioms ThermoBlowup.serCoef_differentiable
#print axioms ThermoBlowup.serCoef_tsum_differentiable
#print axioms ThermoBlowup.serSol_hasDerivAt
#print axioms ThermoBlowup.serSol1_hasDerivAt
#print axioms ThermoBlowup.serSol_ode
#print axioms ThermoBlowup.serSol_even_zero
#print axioms ThermoBlowup.serSol1_even_zero
#print axioms ThermoBlowup.serSol_odd_zero
#print axioms ThermoBlowup.serSol1_odd_zero
#print axioms ThermoBlowup.serSol_differentiable
#print axioms ThermoBlowup.serSol1_differentiable
-- Holomorphy and uniqueness of the outer coefficient (sectorcoupledv4:outer)
#print axioms ThermoBlowup.abel_identity
#print axioms ThermoBlowup.serSol_wronskian
#print axioms ThermoBlowup.even_logDeriv_eq
#print axioms ThermoBlowup.shootG_ode
#print axioms ThermoBlowup.shoot_close
#print axioms ThermoBlowup.rootVm_differentiableAt
#print axioms ThermoBlowup.shootU_differentiableOn
#print axioms ThermoBlowup.shootU_tendsto
#print axioms ThermoBlowup.recU1_eq
#print axioms ThermoBlowup.recU1_differentiableOn
#print axioms ThermoBlowup.serSol_even_ne_zero
#print axioms ThermoBlowup.even_logDeriv_series
#print axioms ThermoBlowup.cout_sector_facts
#print axioms ThermoBlowup.cOut_eq
#print axioms ThermoBlowup.sector_cout_holomorphic
-- Abstract backward Riccati fixed point; recessive solutions without a sector condition
#print axioms ThermoBlowup.fpPhi_re_lower
#print axioms ThermoBlowup.fpT_norm_le
#print axioms ThermoBlowup.fpT_lipschitz
#print axioms ThermoBlowup.fpT_eq_ftc
#print axioms ThermoBlowup.riccati_fixed_point
#print axioms ThermoBlowup.rootW_re_low
#print axioms ThermoBlowup.rootQ_facts_low
#print axioms ThermoBlowup.rootQ_hasDerivAt_low
#print axioms ThermoBlowup.rootVmd_quadratic
#print axioms ThermoBlowup.rootVmd_hasDerivAt
#print axioms ThermoBlowup.rootVmd_norm_le
#print axioms ThermoBlowup.recessive_exists_low
-- Second-order recessive expansion (lowv4:Uexp)
#print axioms ThermoBlowup.recessive_error_hasDerivAt_low
#print axioms ThermoBlowup.quasi_bound
#print axioms ThermoBlowup.quasi_deriv_bound
#print axioms ThermoBlowup.low_rate_bound
#print axioms ThermoBlowup.low_factor_hasDerivAt
#print axioms ThermoBlowup.recessive_second_order
#print axioms ThermoBlowup.thermal_expansion_identity
#print axioms ThermoBlowup.recessive_U_expansion
#print axioms ThermoBlowup.lowv4_Uexp
-- Holomorphy of the recessive logarithmic derivative without sector condition; pocketv4 thermal branch
#print axioms ThermoBlowup.shG_ode
#print axioms ThermoBlowup.shoot_close_low
#print axioms ThermoBlowup.rootVmd_differentiableAt_low
#print axioms ThermoBlowup.shU_tendsto_low
#print axioms ThermoBlowup.recUlow_eq
#print axioms ThermoBlowup.shU_differentiableOn_low
#print axioms ThermoBlowup.recUlow_differentiableOn
#print axioms ThermoBlowup.recUlow_gaussian
#print axioms ThermoBlowup.pocket_thermal_branch
-- The even expansion (lowv4:Vexp) without Kummer functions: forward dominant Riccati, escape, non-recessiveness, compactness, rescaling
#print axioms ThermoBlowup.vc_forward_gauss
#print axioms ThermoBlowup.mills_forward
#print axioms ThermoBlowup.rootV_quadratic_low
#print axioms ThermoBlowup.rootV_hasDerivAt_low
#print axioms ThermoBlowup.dominant_facts
#print axioms ThermoBlowup.dominant_error_hasDerivAt
#print axioms ThermoBlowup.dominant_bounds
#print axioms ThermoBlowup.dominant_h_hasDerivAt
#print axioms ThermoBlowup.integral_inv_cube_le
#print axioms ThermoBlowup.dominant_factor_exists
#print axioms ThermoBlowup.dominant_forcing_small
#print axioms ThermoBlowup.dominant_first_order
#print axioms ThermoBlowup.dominant_forcing_bound
#print axioms ThermoBlowup.dominant_second_order
#print axioms ThermoBlowup.dominant_root_algebra
#print axioms ThermoBlowup.dominant_expansion
#print axioms ThermoBlowup.escape_T_hasDerivAt
#print axioms ThermoBlowup.escape_p_bounds
#print axioms ThermoBlowup.exp_neg_le_inv
#print axioms ThermoBlowup.even_escape
#print axioms ThermoBlowup.tendsto_pow_mul_exp_neg_sq
#print axioms ThermoBlowup.energy_sign
#print axioms ThermoBlowup.recessive_growth
#print axioms ThermoBlowup.recessive_shift_bound
#print axioms ThermoBlowup.hermite_W_bounds
#print axioms ThermoBlowup.even_not_recessive
#print axioms ThermoBlowup.exp_gauss_le_inv_pow5
#print axioms ThermoBlowup.even_expansion_scaled
#print axioms ThermoBlowup.serCoef_scale
#print axioms ThermoBlowup.serSol_scale
#print axioms ThermoBlowup.serSol1_scale
#print axioms ThermoBlowup.lowv4_Vexp
#print axioms ThermoBlowup.shU_one_eq
#print axioms ThermoBlowup.recU1_eq_recUlow
#print axioms ThermoBlowup.recUlow_thermal
-- The low-annulus outer coefficient (lowv4:cexp) and its holomorphy
#print axioms ThermoBlowup.cexp_shift_algebra
#print axioms ThermoBlowup.cexp_m_bound
#print axioms ThermoBlowup.lowv4_cexp
#print axioms ThermoBlowup.cOut_differentiableAt
#print axioms ThermoBlowup.lowv4_cexp_holomorphic
-- The Kummer series M(b,1/2,s), G, G': small-parameter estimates (pocketv4:Msmall), ratio expansions (pocketv4:Gexp), (pocketv4:gexp), Kummer identification of the even solutions
#print axioms ThermoBlowup.ode_unique
#print axioms ThermoBlowup.pochHalf_succ
#print axioms ThermoBlowup.pochHalf_pos
#print axioms ThermoBlowup.pochHalf_one
#print axioms ThermoBlowup.pochHalf_ge_factorial
#print axioms ThermoBlowup.kumCoef_succ
#print axioms ThermoBlowup.prodB_succ
#print axioms ThermoBlowup.gCoef_pos
#print axioms ThermoBlowup.kumCoef_succ_eq
#print axioms ThermoBlowup.harmR_succ
#print axioms ThermoBlowup.harmR_nonneg
#print axioms ThermoBlowup.harmR_mono
#print axioms ThermoBlowup.harmR_le_log
#print axioms ThermoBlowup.prodB_sub_one_le
#print axioms ThermoBlowup.prodB_sub_one_le'
#print axioms ThermoBlowup.weighted_tail_le
#print axioms ThermoBlowup.gCoef_mul
#print axioms ThermoBlowup.inv_pochHalf_le
#print axioms ThermoBlowup.gCoef_le
#print axioms ThermoBlowup.summable_two_pow_div
#print axioms ThermoBlowup.kumF_term_le
#print axioms ThermoBlowup.kumF_summable
#print axioms ThermoBlowup.kumG_summable
#print axioms ThermoBlowup.kumF1_term_le
#print axioms ThermoBlowup.summable_shift_two_pow_div
#print axioms ThermoBlowup.kumF1_summable
#print axioms ThermoBlowup.kumG_hasDerivAt
#print axioms ThermoBlowup.kumF_hasDerivAt
#print axioms ThermoBlowup.kumF_ode
#print axioms ThermoBlowup.harmR_le_nat
#print axioms ThermoBlowup.one_le_harmR
#print axioms ThermoBlowup.prodB_norm_le
#print axioms ThermoBlowup.kumM_tail_summable
#print axioms ThermoBlowup.kumM_summable
#print axioms ThermoBlowup.kumM1_summable
#print axioms ThermoBlowup.kum_exp_quarter_le
#print axioms ThermoBlowup.kum_weight_step
#print axioms ThermoBlowup.gCoef_succ
#print axioms ThermoBlowup.kum_index_bound
#print axioms ThermoBlowup.kum_weight_mono
#print axioms ThermoBlowup.kumM_small
#print axioms ThermoBlowup.kumM1_small
#print axioms ThermoBlowup.kumF_nonneg_terms
#print axioms ThermoBlowup.pochHalf_four
#print axioms ThermoBlowup.kumF_ge_cube
#print axioms ThermoBlowup.kumF_ge_two
#print axioms ThermoBlowup.kumF_pos
#print axioms ThermoBlowup.kumG_le
#print axioms ThermoBlowup.kumG_pos
#print axioms ThermoBlowup.kumF_ratio
#print axioms ThermoBlowup.linear_mills
#print axioms ThermoBlowup.kum_q_bound
#print axioms ThermoBlowup.exp_half_le_cube
#print axioms ThermoBlowup.kum_g_expansion
#print axioms ThermoBlowup.kum_ratio_identity
#print axioms ThermoBlowup.serCoef_kummer
#print axioms ThermoBlowup.serSol_kummer
#print axioms ThermoBlowup.serSol1_kummer
#print axioms ThermoBlowup.serSol_kummer_transform
#print axioms ThermoBlowup.even_logDeriv_kummer
-- The algebraic core of (pocketv4:outerformula), growth of G, the shift d
#print axioms ThermoBlowup.kum_logderiv_ratio
#print axioms ThermoBlowup.eps2_algebra
#print axioms ThermoBlowup.eps1_algebra
#print axioms ThermoBlowup.ident_algebra
#print axioms ThermoBlowup.pocket_core
#print axioms ThermoBlowup.kumS_ge
#print axioms ThermoBlowup.kum_q_bounds
#print axioms ThermoBlowup.kumG_growth
#print axioms ThermoBlowup.kumW_le
#print axioms ThermoBlowup.eventually_pow_mul_exp_le
#print axioms ThermoBlowup.pocket_d_bound
-- Lemma pocketv4:outer, the representation (pocketv4:outerformula)
#print axioms ThermoBlowup.log_bound_three
#print axioms ThermoBlowup.log_le_lin
#print axioms ThermoBlowup.pow_le_mul_exp_of
#print axioms ThermoBlowup.pocket_b_tiny
#print axioms ThermoBlowup.pocket_eps1_scalar
#print axioms ThermoBlowup.pocket_eps2_scalar
#print axioms ThermoBlowup.pocket_outer_at
#print axioms ThermoBlowup.pocket_outer_formula
-- Lemma pocketv4:outer, the weak and central circles (pocketv4:weakcircle), (pocketv4:centralcircle), holomorphy of the remainders
#print axioms ThermoBlowup.integral_logDeriv_linfrac
#print axioms ThermoBlowup.integral_logDeriv_const_div
#print axioms ThermoBlowup.ratio_perturb
#print axioms ThermoBlowup.kumG_half_lower
#print axioms ThermoBlowup.pocket_R0_identity
#print axioms ThermoBlowup.pocket_g_identity
#print axioms ThermoBlowup.pocket_inv_identity
#print axioms ThermoBlowup.pocket_R0_identity'
#print axioms ThermoBlowup.pocket_windings
#print axioms ThermoBlowup.pkEps1_differentiableAt
#print axioms ThermoBlowup.pkEps2_differentiableAt
#print axioms ThermoBlowup.kumM_ne_zero_of_serSol
#print axioms ThermoBlowup.pocket_remainders_holomorphic
-- Lemma pocketv4:outer, reality of the remainders on the real axis
#print axioms ThermoBlowup.im_tsum_eq_zero
#print axioms ThermoBlowup.im_mul_eq_zero
#print axioms ThermoBlowup.im_div_eq_zero
#print axioms ThermoBlowup.im_add_eq_zero
#print axioms ThermoBlowup.im_sub_eq_zero
#print axioms ThermoBlowup.im_ofReal_pow
#print axioms ThermoBlowup.kumCoef_im
#print axioms ThermoBlowup.kumM_im
#print axioms ThermoBlowup.kumM1_im
#print axioms ThermoBlowup.serCoef_im
#print axioms ThermoBlowup.serSol_im
#print axioms ThermoBlowup.serSol1_im
#print axioms ThermoBlowup.rootQ_im
#print axioms ThermoBlowup.rootVmd_im
#print axioms ThermoBlowup.shG_im
#print axioms ThermoBlowup.shG1_im
#print axioms ThermoBlowup.shU_im
#print axioms ThermoBlowup.recUlow_im
#print axioms ThermoBlowup.recU1_im
#print axioms ThermoBlowup.pocketEps1_im
#print axioms ThermoBlowup.pocketEps2_im
#print axioms ThermoBlowup.pocket_remainders_real
-- The absolute asymptotics of G (pocketv4:Gexp) through the Gamma integral
#print axioms ThermoBlowup.rpow_neg_half_eq
#print axioms ThermoBlowup.kumH_hasDerivAt
#print axioms ThermoBlowup.kumH_zero
#print axioms ThermoBlowup.kumH_continuous
#print axioms ThermoBlowup.gamma_half_integrable
#print axioms ThermoBlowup.kumH_tendsto
#print axioms ThermoBlowup.kumH_tail
#print axioms ThermoBlowup.kumF_asymp
#print axioms ThermoBlowup.exp_neg_le_six_div_cube
#print axioms ThermoBlowup.kumG_asymp
#print axioms ThermoBlowup.kumG_half_asymp
-- Theorem pocketv4:reduction, the endpoint estimates (pocketv4:endpoints)
#print axioms ThermoBlowup.recUlow_gaussian_at
#print axioms ThermoBlowup.pocket_thermal_branch_at
#print axioms ThermoBlowup.even_logDeriv_kummer_at
#print axioms ThermoBlowup.kumG_growth_upper
#print axioms ThermoBlowup.kumF_div_kumG_sub_one
#print axioms ThermoBlowup.kum_quotient
#print axioms ThermoBlowup.kum_endpoint
#print axioms ThermoBlowup.kumG_near
#print axioms ThermoBlowup.pocket_endpoints_at
#print axioms ThermoBlowup.pocket_endpoints
#print axioms ThermoBlowup.logDeriv_riccati
#print axioms ThermoBlowup.recUlow_eq_fixed
-- Theorem pocketv4:reduction, the endpoint quotient near x = 1 (Riccati derivative bounds, replacement of the cut)
#print axioms ThermoBlowup.pocketQ_one
#print axioms ThermoBlowup.quot_deriv_norm
#print axioms ThermoBlowup.pocket_reduction_lipschitz
-- Theorem lowv4:theorem, the Schur complement count of the characteristic values
#print axioms ThermoBlowup.projE_apply
#print axioms ThermoBlowup.isUnit_one_add_of_sq_zero
#print axioms ThermoBlowup.projE_idem
#print axioms ThermoBlowup.projE_sandwich
#print axioms ThermoBlowup.projE_apply_self
#print axioms ThermoBlowup.one_sub_projE_self
#print axioms ThermoBlowup.e_ne_zero
#print axioms ThermoBlowup.schur_isUnit_iff
#print axioms ThermoBlowup.schur_scalar_eq
#print axioms ThermoBlowup.norm_projE_le
#print axioms ThermoBlowup.norm_one_sub_projE_le
#print axioms ThermoBlowup.schur_remainder_le
#print axioms ThermoBlowup.neumann_inverse_bound
#print axioms ThermoBlowup.frame_charValues_schur
#print axioms ThermoBlowup.norm_eq_one_of_inner_self
#print axioms ThermoBlowup.lowv4_count
-- Theorem lowv4:theorem: the Schur inverse bound, the root location, the first-order poles and the reality
#print axioms ThermoBlowup.schur_inverse_bound
#print axioms ThermoBlowup.norm_sub_ge_of_deriv_near
#print axioms ThermoBlowup.frame_deriv_near
#print axioms ThermoBlowup.frame_root_lower
#print axioms ThermoBlowup.frame_quadratic_lower_off
#print axioms ThermoBlowup.frame_root_location
#print axioms ThermoBlowup.isUnit_conj_pencil
#print axioms ThermoBlowup.lowv4_loc_aux
#print axioms ThermoBlowup.lowv4_inv_aux
#print axioms ThermoBlowup.lowv4_pole_aux
-- Theorem lowv4:theorem, the uniform thresholds
#print axioms ThermoBlowup.lowv4_count_uniform
-- Corollary lowv4:coupled-spectrum, rank-one Riesz projections at simple zeros of the Schur scalar
#print axioms ThermoBlowup.circleIntegral_simple_pole
#print axioms ThermoBlowup.schur_inverse_formula
#print axioms ThermoBlowup.schurG_apply
#print axioms ThermoBlowup.schur_data_differentiableOn
#print axioms ThermoBlowup.range_le_span_of_eq_smul
#print axioms ThermoBlowup.finrank_range_le_one_of_eq_smul
#print axioms ThermoBlowup.rieszP_rank_one_of_schur
-- Corollary lowv4:coupled-spectrum, the coupled operator
#print axioms ThermoBlowup.thermal_resolvent_family
#print axioms ThermoBlowup.fuel_resolvent_family
#print axioms ThermoBlowup.aOneF_differentiableOn
#print axioms ThermoBlowup.wZero_differentiableOn
#print axioms ThermoBlowup.schurOpF_differentiableOn
#print axioms ThermoBlowup.blockA_differentiableOn
#print axioms ThermoBlowup.blockB_differentiableOn
#print axioms ThermoBlowup.blockC_differentiableOn
#print axioms ThermoBlowup.block_inverse_eq
#print axioms ThermoBlowup.coupled_rieszP_rank_one
#print axioms ThermoBlowup.mem_ball_of_mem_closedBall_frame
#print axioms ThermoBlowup.lowv4_coupled_rank_one
-- Corollary lowv4:coupled-spectrum for the constructed family
#print axioms ThermoBlowup.mem_nonEig_ouGenLin
#print axioms ThermoBlowup.commonOp_congr
#print axioms ThermoBlowup.mem_nonEig_commonLin
#print axioms ThermoBlowup.frame_region_nonEig
#print axioms ThermoBlowup.lowv4_coupled_family
-- Corollary lowv4:coupled-spectrum, the scales of the family
#print axioms ThermoBlowup.family_a_mu_large
-- Hilbert-Schmidt integral operators and compactness of continuous kernels
#print axioms ThermoBlowup.kernel_pointwise_le
#print axioms ThermoBlowup.kernel_lintegral_le
#print axioms ThermoBlowup.kerFun_aestronglyMeasurable
#print axioms ThermoBlowup.lintegral_sq_lt_top_of_memLp
#print axioms ThermoBlowup.kerFun_memLp
#print axioms ThermoBlowup.kerFun_eLpNorm_le
#print axioms ThermoBlowup.kernel_integrable_ae
#print axioms ThermoBlowup.kerOp
#print axioms ThermoBlowup.kerOp_apply_ae
#print axioms ThermoBlowup.norm_kerOp_le
#print axioms ThermoBlowup.kerOp_sub
#print axioms ThermoBlowup.norm_kerOp_sub_le
#print axioms ThermoBlowup.kerOp_add
#print axioms ThermoBlowup.kerOp_prod_compact
#print axioms ThermoBlowup.IsSepFun.add
#print axioms ThermoBlowup.IsSepFun.mul
#print axioms ThermoBlowup.IsSepFun.const
#print axioms ThermoBlowup.IsSepFun.fst
#print axioms ThermoBlowup.IsSepFun.snd
#print axioms ThermoBlowup.sepSubalgebra_separatesPoints
#print axioms ThermoBlowup.exists_sepFun_near
#print axioms ThermoBlowup.isCompactOperator_of_forall_approx
#print axioms ThermoBlowup.toReal_rpow_half_le
#print axioms ThermoBlowup.lintegral_kernel_lt_top
#print axioms ThermoBlowup.memLp_indicator_Icc
#print axioms ThermoBlowup.memLp_prod_kernel
#print axioms ThermoBlowup.kerOp_zero
#print axioms ThermoBlowup.kerOp_congr
#print axioms ThermoBlowup.memLp_sum_prod_kernel
#print axioms ThermoBlowup.kerOp_sum_prod_compact
#print axioms ThermoBlowup.kerOp_compact_of_continuous
-- Lemma thresholdv4:lemma, operator form
#print axioms ThermoBlowup.S0C_continuous
#print axioms ThermoBlowup.S0C_memLp
#print axioms ThermoBlowup.thresholdOp_compact
#print axioms ThermoBlowup.thresholdOp_apply_ae
#print axioms ThermoBlowup.memLp_ofReal_of_sq
#print axioms ThermoBlowup.continuous_uVec
#print axioms ThermoBlowup.continuous_vVec
#print axioms ThermoBlowup.innerTheta_le_rho
#print axioms ThermoBlowup.integrable_vVec_sq
#print axioms ThermoBlowup.eL_ae
#print axioms ThermoBlowup.uL_ae
#print axioms ThermoBlowup.vL_ae
#print axioms ThermoBlowup.inner_ofReal_ae
#print axioms ThermoBlowup.eL_inner_self
#print axioms ThermoBlowup.eL_uL_vL
#print axioms ThermoBlowup.thresholdOp_eL
#print axioms ThermoBlowup.lintegral_eVec_mul_lt_top
#print axioms ThermoBlowup.threshold_swap_integrable
#print axioms ThermoBlowup.inner_eL_thresholdOp
#print axioms ThermoBlowup.thresholdOp_fixed
#print axioms ThermoBlowup.threshold_B0_isUnit
-- Theorem lowv4:theorem with the actual threshold operator
#print axioms ThermoBlowup.conjU_apply
#print axioms ThermoBlowup.conjU_mul
#print axioms ThermoBlowup.conjU_one
#print axioms ThermoBlowup.conjU_sub
#print axioms ThermoBlowup.conjU_add
#print axioms ThermoBlowup.conjU_smul
#print axioms ThermoBlowup.norm_conjU_le
#print axioms ThermoBlowup.conjU_symm_conjU
#print axioms ThermoBlowup.conjU_isUnit
#print axioms ThermoBlowup.projE_symm
#print axioms ThermoBlowup.rankOne_symm
#print axioms ThermoBlowup.lowv4_threshold_family
-- Theorem lowv4:theorem, reality of the frame eigenvalues (conjugation symmetry of the Schur family)
#print axioms ThermoBlowup.memLp_conj
#print axioms ThermoBlowup.lpConj
#print axioms ThermoBlowup.lpConj_ae
#print axioms ThermoBlowup.lpConj_lpConj
#print axioms ThermoBlowup.lpConj_add
#print axioms ThermoBlowup.lpConj_smul
#print axioms ThermoBlowup.lpConj_zero
#print axioms ThermoBlowup.lpConj_sub
#print axioms ThermoBlowup.lpConj_bijective
#print axioms ThermoBlowup.resolvent_conj
#print axioms ThermoBlowup.nonEig_conj
#print axioms ThermoBlowup.isUnit_iff_of_conj
#print axioms ThermoBlowup.repr_lpConj
#print axioms ThermoBlowup.repr_lpConj'
#print axioms ThermoBlowup.lpConj_repr_symm
#print axioms ThermoBlowup.lpConj_mem_ouDomain
#print axioms ThermoBlowup.ouGen_lpConj
#print axioms ThermoBlowup.Mult.op_lpConj
#print axioms ThermoBlowup.lamUnit_l2Conj
#print axioms ThermoBlowup.commonOp_lpConj
#print axioms ThermoBlowup.schurOp_conj
#print axioms ThermoBlowup.isUnit_one_sub_schurOp_conj
-- Theorem transv4:theorem / lowv4:reduction, the exact zone identity and the energy tools
#print axioms ThermoBlowup.halfline_energy_identity
#print axioms ThermoBlowup.trace_bound
#print axioms ThermoBlowup.trace_bound_len
#print axioms ThermoBlowup.hlEnergy_eq
#print axioms ThermoBlowup.hlEnergy_robin
#print axioms ThermoBlowup.sqrt_energy_le
#print axioms ThermoBlowup.hlEnergy_hasDerivAt
#print axioms ThermoBlowup.hlEnergy_decay
#print axioms ThermoBlowup.hlEnergy_robin_trace
#print axioms ThermoBlowup.integral_norm_le_sqrt_mul
#print axioms ThermoBlowup.hasDerivAt_idealSol
#print axioms ThermoBlowup.hasDerivAt_idealSolD
#print axioms ThermoBlowup.idealSol_left
#print axioms ThermoBlowup.idealSol_right
#print axioms ThermoBlowup.idealSol_eq_integral
#print axioms ThermoBlowup.norm_idealSol_le
#print axioms ThermoBlowup.cone_re_nonneg
#print axioms ThermoBlowup.riccati_compare
#print axioms ThermoBlowup.cone_norm_mono
#print axioms ThermoBlowup.cold_robin
#print axioms ThermoBlowup.freeH_hasDerivAt
#print axioms ThermoBlowup.freeH1_hasDerivAt
#print axioms ThermoBlowup.freeH1_div_freeH
#print axioms ThermoBlowup.fuel_sol_classical
#print axioms ThermoBlowup.therm_sol_classical
#print axioms ThermoBlowup.fuel_cold_robin
#print axioms ThermoBlowup.therm_cold_robin
#print axioms ThermoBlowup.therm_resolvent_adjoint
#print axioms ThermoBlowup.bracket_identity
#print axioms ThermoBlowup.inner_eq_setIntegral
#print axioms ThermoBlowup.cold_part
#print axioms ThermoBlowup.hot_part
#print axioms ThermoBlowup.therm_resolvent_norm
#print axioms ThermoBlowup.therm_conjRep_bound
#print axioms ThermoBlowup.therm_flux
#print axioms ThermoBlowup.recessive_green
#print axioms ThermoBlowup.far_norm_antitone
#print axioms ThermoBlowup.gauss_transform
#print axioms ThermoBlowup.ideal_pullback
#print axioms ThermoBlowup.zone_identity
-- Equation lowv4:reduction, the unitary inner scaling, the local outer facts, the fuel comparison by energy and the block tools
#print axioms ThermoBlowup.gXi_injective
#print axioms ThermoBlowup.hasDerivAt_gXi
#print axioms ThermoBlowup.lintegral_gXi
#print axioms ThermoBlowup.gXi_preimage_null
#print axioms ThermoBlowup.gEta_preimage_null
#print axioms ThermoBlowup.lintegral_uFun
#print axioms ThermoBlowup.lintegral_vFun
#print axioms ThermoBlowup.memLp_uFun
#print axioms ThermoBlowup.memLp_vFun
#print axioms ThermoBlowup.gaugeU
#print axioms ThermoBlowup.gaugeU_ae
#print axioms ThermoBlowup.gaugeU_symm_ae
#print axioms ThermoBlowup.vFun_of_ge
#print axioms ThermoBlowup.gaugeU_symm_ae_aff
#print axioms ThermoBlowup.ratio_sub_one_le
#print axioms ThermoBlowup.ratio_near_one
#print axioms ThermoBlowup.local_outer
#print axioms ThermoBlowup.hasDerivAt_evenV
#print axioms ThermoBlowup.hasDerivAt_recU
#print axioms ThermoBlowup.cOut_eq_chatC
#print axioms ThermoBlowup.chatC_lipschitz
#print axioms ThermoBlowup.idealSolD_left_robin
#print axioms ThermoBlowup.energy_compare
#print axioms ThermoBlowup.energy_sup
#print axioms ThermoBlowup.integral_mul_le_sqrt
#print axioms ThermoBlowup.norm_integral_mul_le
#print axioms ThermoBlowup.inner_toL2
#print axioms ThermoBlowup.norm_toL2
#print axioms ThermoBlowup.inner_toL2_uL
#print axioms ThermoBlowup.inner_vL_toL2
#print axioms ThermoBlowup.inner_toL2_threshold
#print axioms ThermoBlowup.integral_mul_le_sqrt_measure
#print axioms ThermoBlowup.norm_sq_eq_setIntegral
#print axioms ThermoBlowup.therm_sup_rep
#print axioms ThermoBlowup.therm_sup_deriv
#print axioms ThermoBlowup.fuel_norm_le
#print axioms ThermoBlowup.recY_facts
-- Equation lowv4:reduction, the block estimate on J × J (inner fuel equation, fuel comparison, main term, rank-one term, cold and hot remainders)
#print axioms ThermoBlowup.integrableOn_Ioi_affine_iff
#print axioms ThermoBlowup.hasDerivAt_xof
#print axioms ThermoBlowup.fuel_eta_ode
#print axioms ThermoBlowup.natW_sq_le
#print axioms ThermoBlowup.fuel_eta_L2
#print axioms ThermoBlowup.idealSol_tail
#print axioms ThermoBlowup.theta_cold_lower
#print axioms ThermoBlowup.uMinus_cold
#print axioms ThermoBlowup.theta_hot_ratio
#print axioms ThermoBlowup.uVec_le_one
#print axioms ThermoBlowup.R0_uVec_hot
#print axioms ThermoBlowup.idealSol_bounds
#print axioms ThermoBlowup.one_add_sq_le_exp
#print axioms ThermoBlowup.fQ_re
#print axioms ThermoBlowup.norm_Aprime_le
#print axioms ThermoBlowup.fuel_block
#print axioms ThermoBlowup.energy_compare_sup
#print axioms ThermoBlowup.inner_conjU_schur
#print axioms ThermoBlowup.sr_gauge_ae
#print axioms ThermoBlowup.vanish_closed
#print axioms ThermoBlowup.setIntegral_Ioi_xof
#print axioms ThermoBlowup.integral_gW_sq_le
#print axioms ThermoBlowup.integral_gW_norm_le
#print axioms ThermoBlowup.main_term_bound
#print axioms ThermoBlowup.far_gauss_integral
#print axioms ThermoBlowup.thermal_rank_data
#print axioms ThermoBlowup.gauge_src_norm
#print axioms ThermoBlowup.block_cold
#print axioms ThermoBlowup.block_hot
#print axioms ThermoBlowup.Kn_natW
#print axioms ThermoBlowup.main_cov
#print axioms ThermoBlowup.fσ_gauge
#print axioms ThermoBlowup.BlockHyp.tExp_bounds
#print axioms ThermoBlowup.BlockHyp.wA_bounds
#print axioms ThermoBlowup.BlockHyp.wB_bounds
#print axioms ThermoBlowup.fuel_factor
#print axioms ThermoBlowup.block_fuel
#print axioms ThermoBlowup.block_main
#print axioms ThermoBlowup.rank_algebra
#print axioms ThermoBlowup.telescope3
#print axioms ThermoBlowup.BlockHyp.gY_ratio
#print axioms ThermoBlowup.BlockHyp.IY_cov
#print axioms ThermoBlowup.BlockHyp.u_by_fW
#print axioms ThermoBlowup.rank_W
#print axioms ThermoBlowup.chatC_den
#print axioms ThermoBlowup.chatC_le_one
#print axioms ThermoBlowup.BlockHyp.chatC_close
#print axioms ThermoBlowup.BlockHyp.Af_bounds
#print axioms ThermoBlowup.BlockHyp.fW_ends
#print axioms ThermoBlowup.rank_bound
#print axioms ThermoBlowup.block_kappa_bound
#print axioms ThermoBlowup.fuel_far_gauge
#print axioms ThermoBlowup.kt_bound
#print axioms ThermoBlowup.hot_term_bound
#print axioms ThermoBlowup.cold_term_bound
#print axioms ThermoBlowup.red_block
-- Equation lowv4:reduction, the operator norm by density and the tails (sup form)
#print axioms ThermoBlowup.opNorm_le_of_Cc
#print axioms ThermoBlowup.S0_le_gW
#print axioms ThermoBlowup.pair_tail_le
#print axioms ThermoBlowup.S0_pair_le
#print axioms ThermoBlowup.gaugeU_symm_ae_vFun
#print axioms ThermoBlowup.mult_op_norm_le_of
#print axioms ThermoBlowup.gauge_tail_norm
#print axioms ThermoBlowup.gauge_norm_le
#print axioms ThermoBlowup.schur_pair_bound
#print axioms ThermoBlowup.toL2_split
#print axioms ThermoBlowup.red_opnorm
-- Equation lowv4:reduction, the tails through point bounds and the profile mass
#print axioms ThermoBlowup.pair_point_tail
#print axioms ThermoBlowup.schur_left_tail
#print axioms ThermoBlowup.schur_right_tail
#print axioms ThermoBlowup.red_opnorm_L1
-- The constructed family: fuel adjoint point bound, scale data, error bounds, tail mass, BlockHyp fields
#print axioms ThermoBlowup.fuel_resolvent_eq
#print axioms ThermoBlowup.fuel_adjoint_point
#print axioms ThermoBlowup.asmP_eq_of_max
#print axioms ThermoBlowup.family_scale_data
#print axioms ThermoBlowup.fuelD_le
#print axioms ThermoBlowup.blockErr_le
#print axioms ThermoBlowup.tailErrL1_le
#print axioms ThermoBlowup.eventually_pow_le_exp_half
#print axioms ThermoBlowup.reduction_error_eventually
#print axioms ThermoBlowup.sqrt_mul_rel_le
#print axioms ThermoBlowup.family_tail_mass
#print axioms ThermoBlowup.family_hEb
#print axioms ThermoBlowup.family_hq
#print axioms ThermoBlowup.family_hw
#print axioms ThermoBlowup.family_hmass
#print axioms ThermoBlowup.family_hcold
#print axioms ThermoBlowup.fuel_const_le
-- Theorem lowv4:theorem and Corollary lowv4:coupled-spectrum for the constructed family, unconditionally on the frame region
#print axioms ThermoBlowup.frameBall_facts
#print axioms ThermoBlowup.family_reduction_at
#print axioms ThermoBlowup.lowv4_frame_family
-- Theorem lowv4:theorem, the inverse bound off the discs for the constructed family on the frame region
#print axioms ThermoBlowup.IsResolventOn.eq_of_isResolventOn
#print axioms ThermoBlowup.frame_inverse_uniform
#print axioms ThermoBlowup.lowv4_frame_inverse_family
-- Theorem lowv4:theorem, tools for the whole low annulus: general cold Robin and thermal bounds
#print axioms ThermoBlowup.gronwall_backward
#print axioms ThermoBlowup.cold_system_bound
#print axioms ThermoBlowup.wronskian_cold
#print axioms ThermoBlowup.cold_robin_gen
#print axioms ThermoBlowup.fuel_cold_robin_gen
#print axioms ThermoBlowup.therm_cold_robin_gen
#print axioms ThermoBlowup.therm_norm_gen
#print axioms ThermoBlowup.therm_form_gen
#print axioms ThermoBlowup.therm_sup_rep_gen
#print axioms ThermoBlowup.therm_sup_deriv_gen
-- Theorem lowv4:theorem on the whole low annulus: gauged far field, hot remainder, cold defect, fuel norm, the family and the inverse bound
#print axioms ThermoBlowup.gauge_far_eq
#print axioms ThermoBlowup.far_norm_gauge
#print axioms ThermoBlowup.block_hot_gen
#print axioms ThermoBlowup.BlockHyp.hcold_le
#print axioms ThermoBlowup.kt_bound
#print axioms ThermoBlowup.cold_term_bound
#print axioms ThermoBlowup.hot_term_bound
#print axioms ThermoBlowup.cold_defect_le
#print axioms ThermoBlowup.fuel_opNorm_le
#print axioms ThermoBlowup.lowAnnulus_facts
#print axioms ThermoBlowup.isCompact_lowAnnulusCl
#print axioms ThermoBlowup.lowv4_annulus_family
#print axioms ThermoBlowup.region_inverse_uniform
#print axioms ThermoBlowup.lowv4_annulus_inverse_family
-- Consequences of the annulus inverse bound: the compact scaled set and the central circle
#print axioms ThermoBlowup.compact_from_annulus
#print axioms ThermoBlowup.circle_from_annulus
#print axioms ThermoBlowup.lowv4_compact_inverse_family
#print axioms ThermoBlowup.lowv4_central_circle_family
-- Kummer frame kernel (helper A): log-derivative asymptotics, Wronskian, three-region kernel bound, Kummer comparison, weak-drift majorant
#print axioms ThermoBlowup.KummerFrame.evenH_eq_kumM
#print axioms ThermoBlowup.KummerFrame.evenHd_eq_kumM
#print axioms ThermoBlowup.KummerFrame.recY_logDeriv_asymp
#print axioms ThermoBlowup.KummerFrame.m1_logDeriv_asymp_compact
#print axioms ThermoBlowup.KummerFrame.m1_logDeriv_asymp
#print axioms ThermoBlowup.KummerFrame.wronskian_const
#print axioms ThermoBlowup.KummerFrame.m2_wronskian_bounds_compact
#print axioms ThermoBlowup.KummerFrame.m2_wronskian_bounds
#print axioms ThermoBlowup.KummerFrame.frameKernel_diag
#print axioms ThermoBlowup.KummerFrame.m3_frameKernel_bounds
#print axioms ThermoBlowup.KummerFrame.m4_kummer_comparison_diffusivity
#print axioms ThermoBlowup.KummerFrame.m4_kummer_comparison
#print axioms ThermoBlowup.KummerFrame.weakdrift_kummer_majorant
-- The central count without det2: scalar ranks, model identity, derivatives, blocks, family data
#print axioms ThermoBlowup.summable_one_div_succ_sq
#print axioms ThermoBlowup.isHS_freeResolvent
#print axioms ThermoBlowup.resolvent_eq_freeResolvent
#print axioms ThermoBlowup.isHS_thermal_resolvent
#print axioms ThermoBlowup.rieszP_thermal_eq
#print axioms ThermoBlowup.finrank_rieszP_thermal
#print axioms ThermoBlowup.model_inner_eq
#print axioms ThermoBlowup.model_inverse_inner
#print axioms ThermoBlowup.integral_logDeriv_near_const
#print axioms ThermoBlowup.CommonHyp.regResF_hasDerivAt
#print axioms ThermoBlowup.rieszP_fuel_eq
#print axioms ThermoBlowup.finrank_range_commonProj
#print axioms ThermoBlowup.rieszP_prodMap
#print axioms ThermoBlowup.finrank_range_prodMap
#print axioms ThermoBlowup.IsResolventOn.hasDerivAt
#print axioms ThermoBlowup.schurOp_hasDerivAt
#print axioms ThermoBlowup.coupled_resolvent_rep
#print axioms ThermoBlowup.coupled_resolvent_blocks
#print axioms ThermoBlowup.cout_central_winding
#print axioms ThermoBlowup.centralData_of_annulus
#print axioms ThermoBlowup.central_count_family_data
-- Central data on two nested circles
#print axioms ThermoBlowup.lowAnnulus_mono
#print axioms ThermoBlowup.central_count_family_data₂
-- The block estimate with thermal and rank-one inputs as hypotheses (core forms)
#print axioms ThermoBlowup.red_block_core
#print axioms ThermoBlowup.annulus_inputs
#print axioms ThermoBlowup.rank_bound_G
#print axioms ThermoBlowup.blockErr_eq
#print axioms ThermoBlowup.schur_left_tail_core
#print axioms ThermoBlowup.schur_right_tail_core
#print axioms ThermoBlowup.tailErrL1_eq
#print axioms ThermoBlowup.blockErrG_nonneg
#print axioms ThermoBlowup.red_opnorm_core
-- The pocket thermal bounds by the pole split
#print axioms ThermoBlowup.therm_sup_rep_of_norm
#print axioms ThermoBlowup.ouGen_hZeroD
#print axioms ThermoBlowup.therm_pole_split
#print axioms ThermoBlowup.therm_pole_split_point
#print axioms ThermoBlowup.resWeight_anti
#print axioms ThermoBlowup.resWeight_le
#print axioms ThermoBlowup.pocket_global_point
#print axioms ThermoBlowup.inner_b0_strip
#print axioms ThermoBlowup.pocket_strip_point
#print axioms ThermoBlowup.red_opnorm_pocket
-- The pocket reduction for the constructed family
#print axioms ThermoBlowup.family_tail_mass_pow
#print axioms ThermoBlowup.pocket_outer
#print axioms ThermoBlowup.muK_le_nu
#print axioms ThermoBlowup.blockErrG_le_blockErr
#print axioms ThermoBlowup.tailErrG_pocket_le
#print axioms ThermoBlowup.pocket_error_eventually
#print axioms ThermoBlowup.hermC_zero_inv_sq_le
#print axioms ThermoBlowup.pocket_scalars
#print axioms ThermoBlowup.pocket_reduction_at
#print axioms ThermoBlowup.shift_kumG_eventually
#print axioms ThermoBlowup.pocketv4_reduction_family
-- The model inverse for small outer coefficients and the conditions on the two pocket circles
#print axioms ThermoBlowup.model_inverse_small
#print axioms ThermoBlowup.weak_circle_conditions
#print axioms ThermoBlowup.pocket_circle_conditions
-- The data of the constructed family on the pocket circles
#print axioms ThermoBlowup.thrM_nonneg
#print axioms ThermoBlowup.thrN_nonneg
#print axioms ThermoBlowup.thrT_nonneg
#print axioms ThermoBlowup.four_le_pocketN0
#print axioms ThermoBlowup.rieszP_eq_zero_of_closedBall
#print axioms ThermoBlowup.kumG_half_large
#print axioms ThermoBlowup.norm_pocketZ0
#print axioms ThermoBlowup.norm_div_two_a_mul
#print axioms ThermoBlowup.pocket_geometry
#print axioms ThermoBlowup.finiteDimensional_range_zero
#print axioms ThermoBlowup.finrank_range_zero
#print axioms ThermoBlowup.pocket_circles_uniform
#print axioms ThermoBlowup.pocket_count_family_data
-- Eigenvalues from Riesz ranks and the conjugation symmetry of the coupled operator
#print axioms ThermoBlowup.range_rieszP_facts
#print axioms ThermoBlowup.rank_one_eigen
#print axioms ThermoBlowup.eigen_count_le_finrank
#print axioms ThermoBlowup.lpConj_pair_mem
#print axioms ThermoBlowup.coupledOp_lpConj
#print axioms ThermoBlowup.coupled_eigen_conj
#print axioms ThermoBlowup.coupled_rank_one_real
#print axioms ThermoBlowup.coupledOp_profile_congr
-- The scales of the two pocket eigenvalues
#print axioms ThermoBlowup.abs_mul_sub_one_le
#print axioms ThermoBlowup.kumK0_pos
#print axioms ThermoBlowup.kumG_half_vs_Pstar
#print axioms ThermoBlowup.pocket_amp_scale
#print axioms ThermoBlowup.pocket_X_close
#print axioms ThermoBlowup.pocketZ0_scale
#print axioms ThermoBlowup.re_neg_of_weak_disc
#print axioms ThermoBlowup.pocket_lambda_s_asymp
#print axioms ThermoBlowup.scale_error_eventually
#print axioms ThermoBlowup.pocket_cluster_geometry
-- Theorem pocketv4:two from the counts
#print axioms ThermoBlowup.injective_three
#print axioms ThermoBlowup.norm_eq_abs_re_of_im
#print axioms ThermoBlowup.ofReal_re_of_im
#print axioms ThermoBlowup.pocket_two_at
-- Lemma centralprojv4:fuelcolumn: cold continuation, hot weight and column integrals
#print axioms ThermoBlowup.gronwall_backward_forced
#print axioms ThermoBlowup.cold_difference_bound
#print axioms ThermoBlowup.freeH_eq_kumM
#print axioms ThermoBlowup.kumG_nonneg
#print axioms ThermoBlowup.kumG_mono
#print axioms ThermoBlowup.kumM_upper
#print axioms ThermoBlowup.kumM_lower
#print axioms ThermoBlowup.kumG_lower
#print axioms ThermoBlowup.cold_gauss_factor
#print axioms ThermoBlowup.cold_ratio_bound
#print axioms ThermoBlowup.kumW_mono
#print axioms ThermoBlowup.kumW_nonneg
#print axioms ThermoBlowup.cold_integral_bound
#print axioms ThermoBlowup.hasDerivAt_exp_neg_sq
#print axioms ThermoBlowup.hot_weighted_antitone
#print axioms ThermoBlowup.mills_tail
#print axioms ThermoBlowup.one_add_sq_mul_exp_neg_le
#print axioms ThermoBlowup.hot_pointwise_bound
#print axioms ThermoBlowup.hot_integral_bound
#print axioms ThermoBlowup.coldT_nonneg
#print axioms ThermoBlowup.sqrt_ouW
#print axioms ThermoBlowup.cold_shape
#print axioms ThermoBlowup.column_integral_bound
#print axioms ThermoBlowup.ouW_mul_sq_le
#print axioms ThermoBlowup.hot_moment_weight
#print axioms ThermoBlowup.integral_constant_moment
#print axioms ThermoBlowup.column_moment_bound
-- Lemma centralprojv4:fuelcolumn: the strip column, density and the operator form
#print axioms ThermoBlowup.hermFun_one
#print axioms ThermoBlowup.column_strip
#print axioms ThermoBlowup.opNorm_le_of_Cc_vec
#print axioms ThermoBlowup.opNorm_le_comp_symm
#print axioms ThermoBlowup.colQ_eq
#print axioms ThermoBlowup.colQ_nonneg
#print axioms ThermoBlowup.colFac_nonneg
#print axioms ThermoBlowup.momFac_nonneg
#print axioms ThermoBlowup.column_full
-- Proposition centralprojv4:resolvent: elimination, rows, bracket, null vector and the assembled bound
#print axioms ThermoBlowup.elim_bound_rc
#print axioms ThermoBlowup.coupled_eq_elimSol
#print axioms ThermoBlowup.mult_norm_sq_le
#print axioms ThermoBlowup.mult_norm_le_const
#print axioms ThermoBlowup.row_form
#print axioms ThermoBlowup.row_thermal
#print axioms ThermoBlowup.frameD_norm_le
#print axioms ThermoBlowup.frameD_norm_le'
#print axioms ThermoBlowup.sr_frameD_le
#print axioms ThermoBlowup.bracket_eq
#print axioms ThermoBlowup.bracket_bounds
#print axioms ThermoBlowup.ClassicalNeumann.ibp_self
#print axioms ThermoBlowup.ClassicalNeumann.formNormSq_toH
#print axioms ThermoBlowup.frameD_null
#print axioms ThermoBlowup.sr_hermite_zero_le
#print axioms ThermoBlowup.circle_resolvent_bound
-- Lemma centralprojv4:fuelcolumn for the constructed family: cut Kummer data, explicit core and the family columns
#print axioms ThermoBlowup.kumW_le_poly
#print axioms ThermoBlowup.pocket_cut_kummer
#print axioms ThermoBlowup.hermC_one_inv_le
#print axioms ThermoBlowup.exp_one_twelfth_le
#print axioms ThermoBlowup.core_tail_le
#print axioms ThermoBlowup.colQ_one_le
#print axioms ThermoBlowup.core_scales
#print axioms ThermoBlowup.coldT_core
#print axioms ThermoBlowup.colFac_core
#print axioms ThermoBlowup.momA_le
#print axioms ThermoBlowup.momFac_core
#print axioms ThermoBlowup.col_kappa_core
#print axioms ThermoBlowup.xc_sq_lower
#print axioms ThermoBlowup.cut_s_bounds
#print axioms ThermoBlowup.fuelD_le_one_of
#print axioms ThermoBlowup.column_core
#print axioms ThermoBlowup.fuelD_le_blockErrG
#print axioms ThermoBlowup.pocket_column_at
-- Proposition centralprojv4:resolvent for the constructed family: residue rows, pointwise bound, circles and projections
#print axioms ThermoBlowup.repr_add_smul_h0
#print axioms ThermoBlowup.formTerm_add_smul_h0
#print axioms ThermoBlowup.formNormSq_add_smul_h0
#print axioms ThermoBlowup.mem_formDomain_add_smul_h0
#print axioms ThermoBlowup.inner_h0_of_ae
#print axioms ThermoBlowup.commonProj_coeff_le
#print axioms ThermoBlowup.frameD_commonProj_le
#print axioms ThermoBlowup.sr_frameBreg_commonProj_le
#print axioms ThermoBlowup.norm_sub_const_sq
#print axioms ThermoBlowup.integral_Ioi_tail_strip
#print axioms ThermoBlowup.P_le_kumG_half
#print axioms ThermoBlowup.cp_d_le
#print axioms ThermoBlowup.cpTR_le
#print axioms ThermoBlowup.cpRG_le
#print axioms ThermoBlowup.sqrt_Rm_div_le
#print axioms ThermoBlowup.cpRK_le
#print axioms ThermoBlowup.cpKK_le
#print axioms ThermoBlowup.cpAK_le
#print axioms ThermoBlowup.cp_rhs_le
#print axioms ThermoBlowup.rf_t_le
#print axioms ThermoBlowup.Ps_t_le
#print axioms ThermoBlowup.mu_t_le
#print axioms ThermoBlowup.mu_t_le'
#print axioms ThermoBlowup.m_t_le
#print axioms ThermoBlowup.R_t_le
#print axioms ThermoBlowup.delta_t_le
#print axioms ThermoBlowup.norm_F_lower
#print axioms ThermoBlowup.norm_sub_const_le
#print axioms ThermoBlowup.one_le_a_hermC0_sq
#print axioms ThermoBlowup.tau_le
#print axioms ThermoBlowup.rint_bound
#print axioms ThermoBlowup.family_rint
#print axioms ThermoBlowup.family_mass_E
#print axioms ThermoBlowup.pocket_resolvent_core
#print axioms ThermoBlowup.pocket_resolvent_at
#print axioms ThermoBlowup.circle_inverse_simplify
#print axioms ThermoBlowup.pocket_circle_inverse
#print axioms ThermoBlowup.close_scaled
#print axioms ThermoBlowup.close_scaled'
#print axioms ThermoBlowup.eta_small
#print axioms ThermoBlowup.eta_P
#print axioms ThermoBlowup.family_mass_Sr
#print axioms ThermoBlowup.log_Ps_le
#print axioms ThermoBlowup.cpNres_mono
#print axioms ThermoBlowup.cpNres_poly
#print axioms ThermoBlowup.cpNfam_le
#print axioms ThermoBlowup.cpKfin_nonneg
#print axioms ThermoBlowup.cpNres_log_le
#print axioms ThermoBlowup.rieszP_le_of_bound
#print axioms ThermoBlowup.pocketv4_resolvent_family
#print axioms ThermoBlowup.central_circle_bounds
#print axioms ThermoBlowup.centralprojv4_family
-- The basis trace calculus replacing det₂: Hilbert–Schmidt ideal, cyclicity, idempotent traces, contour interchange, block traces, vanishing index
#print axioms ThermoBlowup.BasisTrace.isHS_zero
#print axioms ThermoBlowup.BasisTrace.hsNorm_nonneg
#print axioms ThermoBlowup.BasisTrace.IsHS.adjoint
#print axioms ThermoBlowup.BasisTrace.IsHS.mul_left
#print axioms ThermoBlowup.BasisTrace.IsHS.mul_right
#print axioms ThermoBlowup.BasisTrace.IsHS.add
#print axioms ThermoBlowup.BasisTrace.IsHS.smul
#print axioms ThermoBlowup.BasisTrace.IsHS.sub
#print axioms ThermoBlowup.BasisTrace.IsHS.norm_le
#print axioms ThermoBlowup.BasisTrace.isHS_rankOne
#print axioms ThermoBlowup.BasisTrace.isHS_of_diag
#print axioms ThermoBlowup.BasisTrace.summable_btr_mul
#print axioms ThermoBlowup.BasisTrace.norm_btr_mul_le
#print axioms ThermoBlowup.BasisTrace.btr_mul_comm
#print axioms ThermoBlowup.BasisTrace.isTC_mul
#print axioms ThermoBlowup.BasisTrace.isTC_zero
#print axioms ThermoBlowup.BasisTrace.IsTC.add
#print axioms ThermoBlowup.BasisTrace.IsTC.smul
#print axioms ThermoBlowup.BasisTrace.IsTC.sub
#print axioms ThermoBlowup.BasisTrace.IsTC.mul_left
#print axioms ThermoBlowup.BasisTrace.IsTC.mul_right
#print axioms ThermoBlowup.BasisTrace.isTC_rankOne
#print axioms ThermoBlowup.BasisTrace.IsTC.summable
#print axioms ThermoBlowup.BasisTrace.btr_add
#print axioms ThermoBlowup.BasisTrace.btr_sub
#print axioms ThermoBlowup.BasisTrace.btr_smul
#print axioms ThermoBlowup.BasisTrace.btr_mul_comm_of_isTC
#print axioms ThermoBlowup.BasisTrace.btr_rankOne
#print axioms ThermoBlowup.BasisTrace.btr_idem
#print axioms ThermoBlowup.BasisTrace.HSContinuousOn.continuousOn
#print axioms ThermoBlowup.BasisTrace.HSContinuousOn.mul_left
#print axioms ThermoBlowup.BasisTrace.HSContinuousOn.mul_right
#print axioms ThermoBlowup.BasisTrace.HSContinuousOn.add
#print axioms ThermoBlowup.BasisTrace.HSContinuousOn.smul
#print axioms ThermoBlowup.BasisTrace.HSContinuousOn.mono
#print axioms ThermoBlowup.BasisTrace.hsContinuousOn_const_mul
#print axioms ThermoBlowup.BasisTrace.hsContinuousOn_resolvent
#print axioms ThermoBlowup.BasisTrace.TCContinuousOn.of_mul
#print axioms ThermoBlowup.BasisTrace.TCContinuousOn.add
#print axioms ThermoBlowup.BasisTrace.TCContinuousOn.smul
#print axioms ThermoBlowup.BasisTrace.TCContinuousOn.mul_left
#print axioms ThermoBlowup.BasisTrace.TCContinuousOn.mul_right
#print axioms ThermoBlowup.BasisTrace.TCContinuousOn.mono
#print axioms ThermoBlowup.BasisTrace.tcContinuousOn_rankOne
#print axioms ThermoBlowup.BasisTrace.TCContinuousOn.isTC
#print axioms ThermoBlowup.BasisTrace.TCContinuousOn.continuousOn_btr
#print axioms ThermoBlowup.BasisTrace.btr_circleIntegral
#print axioms ThermoBlowup.BasisTrace.btr₂_idem
#print axioms ThermoBlowup.BasisTrace.blk₁₁_circleIntegral
#print axioms ThermoBlowup.BasisTrace.blk₂₂_circleIntegral
#print axioms ThermoBlowup.BasisTrace.rank_sub_rank_eq_circleIntegral
#print axioms ThermoBlowup.BasisTrace.index_small_vanish
-- Lemma centralv4:pole-count and Theorem centralv4:two without det₂: Hilbert–Schmidt resolvents, the trace identity, the index factorization, n_𝓛 = 2
#print axioms ThermoBlowup.BasisTrace.TCContinuousOn.congr_ct
#print axioms ThermoBlowup.BasisTrace.HSContinuousOn.congr_ct
#print axioms ThermoBlowup.BasisTrace.btr_neg_ct
#print axioms ThermoBlowup.block_one_ring
#print axioms ThermoBlowup.schurDeriv_J_ring
#print axioms ThermoBlowup.isHS_fuel_resolvent
#print axioms ThermoBlowup.trace_blocks_abstract
#print axioms ThermoBlowup.aOneF_eq
#print axioms ThermoBlowup.schurOp_eq_assoc
#print axioms ThermoBlowup.Bm_mul_Cm
#print axioms ThermoBlowup.btr₂_coupled_eq
#print axioms ThermoBlowup.index_alg
#print axioms ThermoBlowup.model_factor
#print axioms ThermoBlowup.index_factor_general
#print axioms ThermoBlowup.index_factor_abstract
#print axioms ThermoBlowup.rankOne_eq_smulRight
#print axioms ThermoBlowup.threshold_transport
#print axioms ThermoBlowup.reduction_transport
#print axioms ThermoBlowup.tc_blocks_abstract
#print axioms ThermoBlowup.finiteDimensional_range_prodMap
#print axioms ThermoBlowup.pole_count_formula
#print axioms ThermoBlowup.central_count_two
#print axioms ThermoBlowup.centralv4_two_family
#print axioms ThermoBlowup.injOn_range_of_nested
#print axioms ThermoBlowup.centralv4_two_small
-- Theorem pocketv4:two: the count with model winding and the theorem for the constructed family
#print axioms ThermoBlowup.pocket_count_formula
#print axioms ThermoBlowup.pocket_circle_count
#print axioms ThermoBlowup.pocket_circle_rank
#print axioms ThermoBlowup.pocketv4_two_ranks_family
#print axioms ThermoBlowup.pocketv4_two_family
-- agmonv4:scalar, M1: the sector, rotated coercivity and the scalar inverse
#print axioms ThermoBlowup.AgmonScalar.sector_of_arg
#print axioms ThermoBlowup.AgmonScalar.sector_rotation
#print axioms ThermoBlowup.AgmonScalar.sector_coercive
#print axioms ThermoBlowup.AgmonScalar.sector_energy_coercive
#print axioms ThermoBlowup.AgmonScalar.sector_apriori
#print axioms ThermoBlowup.AgmonScalar.sector_injective
#print axioms ThermoBlowup.AgmonScalar.sector_inverse_exists
#print axioms ThermoBlowup.AgmonScalar.sector_left_inverse
#print axioms ThermoBlowup.AgmonScalar.sector_inverse_bounds
-- agmonv4:scalar, M2: classical functions, the weak form and the Agmon weighted energy estimate
#print axioms ThermoBlowup.AgmonScalar.Nice.moment_identity
#print axioms ThermoBlowup.AgmonScalar.Nice.sobolev
#print axioms ThermoBlowup.AgmonScalar.inner_commonOp_weak
#print axioms ThermoBlowup.AgmonScalar.formal_coercive
#print axioms ThermoBlowup.AgmonScalar.agmon_absorb_sector
#print axioms ThermoBlowup.AgmonScalar.agmon_core
#print axioms ThermoBlowup.AgmonScalar.agmon_weighted_energy
#print axioms ThermoBlowup.AgmonScalar.agmon_weighted_bounds
-- agmonv4:point and agmonv4:row-column (M3, M4): weighted rows, columns and the pointwise kernel bound
#print axioms ThermoBlowup.AgmonScalar.weighted_point_bound
#print axioms ThermoBlowup.AgmonScalar.weighted_row
#print axioms ThermoBlowup.AgmonScalar.oddLp_orthogonal_eq_bot
#print axioms ThermoBlowup.AgmonScalar.adj_facts
#print axioms ThermoBlowup.AgmonScalar.weighted_col
#print axioms ThermoBlowup.AgmonScalar.weighted_col_energy
#print axioms ThermoBlowup.AgmonScalar.weighted_point_kernel
-- agmonv4:spectral-derivatives (M5) and the packaged Theorem agmonv4:scalar
#print axioms ThermoBlowup.AgmonScalar.ScalarData.resolvent_identity
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_bound
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_identity
#print axioms ThermoBlowup.AgmonScalar.ScalarData.col_transfer
#print axioms ThermoBlowup.AgmonScalar.ScalarData.row_transfer
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_sub
#print axioms ThermoBlowup.AgmonScalar.ScalarData.hasDerivAt_kernel
#print axioms ThermoBlowup.AgmonScalar.ScalarData.hasDerivAt_kernel1
#print axioms ThermoBlowup.AgmonScalar.weighted_cs
#print axioms ThermoBlowup.AgmonScalar.weighted_apply
#print axioms ThermoBlowup.AgmonScalar.ScalarData.deriv1_bound
#print axioms ThermoBlowup.AgmonScalar.ScalarData.deriv2_bound
#print axioms ThermoBlowup.AgmonScalar.ScalarData.deriv_rows_cols
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_bound'
#print axioms ThermoBlowup.AgmonScalar.ScalarData.deriv1_bound'
#print axioms ThermoBlowup.AgmonScalar.ScalarData.deriv2_bound'
#print axioms ThermoBlowup.AgmonScalar.ScalarData.agmonv4_scalar
#print axioms ThermoBlowup.AgmonScalar.ScalarData.sector_of_arg_strict
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_deriv2
#print axioms ThermoBlowup.AgmonScalar.ScalarData.agmonv4_spectral_derivatives
-- Lemma fixedlowv4:localized, Step 2: the compact-parameter Kummer ratio and the cold continuation
#print axioms ThermoBlowup.KummerFrame.kummer_ratio_annulus
#print axioms ThermoBlowup.freeH_eq_evenHd
#print axioms ThermoBlowup.freeH_ratio_annulus
#print axioms ThermoBlowup.coldTr_nonneg
#print axioms ThermoBlowup.cold_integral_ratio
#print axioms ThermoBlowup.column_integral_ratio
-- Lemma fixedlowv4:localized, Step 3: the fixed-low fuel column (strip, operator form, constructed family)
#print axioms ThermoBlowup.column_strip_fl
#print axioms ThermoBlowup.column_full_fl
#print axioms ThermoBlowup.fl_exp_aux1
#print axioms ThermoBlowup.fl_robin_small
#print axioms ThermoBlowup.fl_coldDelta_le
#print axioms ThermoBlowup.fl_coldTr_le
#print axioms ThermoBlowup.fl_exp_aux2
#print axioms ThermoBlowup.fl_colFacR_le
#print axioms ThermoBlowup.fl_kappa_le
#print axioms ThermoBlowup.fl_column_core
#print axioms ThermoBlowup.fl_column_at
-- Theorem fixedlowv4:resolvent at a point of the fixed low circle
#print axioms ThermoBlowup.fl_resolvent_core
-- -- fixed-low resolvent for the constructed family (fixedlowv4:resolvent, ampv4:reducedinverse)
#print axioms ThermoBlowup.sqrt_add_le'
#print axioms ThermoBlowup.fl_cpNres_le
#print axioms ThermoBlowup.fl_bracket_le
#print axioms ThermoBlowup.fl_poly_combine
#print axioms ThermoBlowup.fl_poly_le
#print axioms ThermoBlowup.fl_K1_le
#print axioms ThermoBlowup.fl_tau_le
#print axioms ThermoBlowup.fl_circle_point
#print axioms ThermoBlowup.fl_Za
#print axioms ThermoBlowup.fl_zlow
#print axioms ThermoBlowup.fl_circle_core
#print axioms ThermoBlowup.redInv_norm_le
#print axioms ThermoBlowup.fixedlow_resolvent_family
#print axioms ThermoBlowup.fixedlow_reduced_inverse_family
-- -- ampv4:family: classical steady profiles, the dilation column, the parameter derivative in D(𝓛)
#print axioms ThermoBlowup.PolyBdd.mono_pow
#print axioms ThermoBlowup.PolyBdd.normalize
#print axioms ThermoBlowup.PolyBdd.const
#print axioms ThermoBlowup.PolyBdd.id'
#print axioms ThermoBlowup.PolyBdd.add
#print axioms ThermoBlowup.PolyBdd.neg
#print axioms ThermoBlowup.PolyBdd.sub
#print axioms ThermoBlowup.PolyBdd.mul
#print axioms ThermoBlowup.PolyBdd.const_mul
#print axioms ThermoBlowup.PolyBdd.x_mul
#print axioms ThermoBlowup.PolyBdd.div_const
#print axioms ThermoBlowup.coupledOp_classical
#print axioms ThermoBlowup.SteadyProfile.hasDerivAt_f
#print axioms ThermoBlowup.SteadyProfile.hasDerivAt_f'
#print axioms ThermoBlowup.SteadyProfile.hasDerivAt_w
#print axioms ThermoBlowup.SteadyProfile.hasDerivAt_w'
#print axioms ThermoBlowup.SteadyProfile.hasDerivAt_f2
#print axioms ThermoBlowup.SteadyProfile.hasDerivAt_w2
#print axioms ThermoBlowup.SteadyProfile.continuousOn_f
#print axioms ThermoBlowup.SteadyProfile.continuousOn_f'
#print axioms ThermoBlowup.SteadyProfile.continuousOn_w
#print axioms ThermoBlowup.SteadyProfile.continuousOn_w'
#print axioms ThermoBlowup.SteadyProfile.continuousOn_f2
#print axioms ThermoBlowup.SteadyProfile.continuousOn_w2
#print axioms ThermoBlowup.SteadyProfile.continuousOn_E
#print axioms ThermoBlowup.SteadyProfile.continuousOn_f3
#print axioms ThermoBlowup.SteadyProfile.continuousOn_w3
#print axioms ThermoBlowup.SteadyProfile.polyBdd_f2
#print axioms ThermoBlowup.SteadyProfile.polyBdd_w2
#print axioms ThermoBlowup.SteadyProfile.polyBdd_f3
#print axioms ThermoBlowup.SteadyProfile.polyBdd_w3
#print axioms ThermoBlowup.SteadyProfile.growth_of_polyBdd
#print axioms ThermoBlowup.SteadyProfile.cnF
#print axioms ThermoBlowup.SteadyProfile.cnW
#print axioms ThermoBlowup.SteadyProfile.cnFaU
#print axioms ThermoBlowup.SteadyProfile.cnFaV
#print axioms ThermoBlowup.SteadyProfile.dilation_u
#print axioms ThermoBlowup.SteadyProfile.dilation_v
#print axioms ThermoBlowup.coupledOp_Fa
#print axioms ThermoBlowup.lp_tendsto_seq_of_dominated
#print axioms ThermoBlowup.slope_seq_tendsto
#print axioms ThermoBlowup.sub_le_of_deriv_le
#print axioms ThermoBlowup.quot_le_of_deriv_le
#print axioms ThermoBlowup.coupledOp_closed
#print axioms ThermoBlowup.lp_slope_seq
#print axioms ThermoBlowup.memLp_of_polyBdd
#print axioms ThermoBlowup.param_row_u
#print axioms ThermoBlowup.param_row_v
#print axioms ThermoBlowup.abs_four_le
#print axioms ThermoBlowup.polyBdd_cpow
#print axioms ThermoBlowup.coupled_param_deriv
#print axioms ThermoBlowup.family_G_identity
#print axioms ThermoBlowup.polyBdd_of_deriv
#print axioms ThermoBlowup.steady_profile_family
#print axioms ThermoBlowup.four_a_exp_mono
#print axioms ThermoBlowup.abs_le_of_mul_le'
#print axioms ThermoBlowup.ampv4_family_column
#print axioms ThermoBlowup.ampv4_family_G
-- -- ampv4:family: the core of G and the lower bound ‖G‖ ≥ cβa^{-1/4}
#print axioms ThermoBlowup.core_exp_le
#print axioms ThermoBlowup.core_fprime_le
#print axioms ThermoBlowup.core_dfprime_le
#print axioms ThermoBlowup.core_facts
#print axioms ThermoBlowup.core_small
#print axioms ThermoBlowup.core_dfprime_family
#print axioms ThermoBlowup.ampv4_G_core
#print axioms ThermoBlowup.lp_norm_ge_of_core
#print axioms ThermoBlowup.ampv4_family_G_lower
-- -- ampv4:theorem: the sharp amplitude scale |λ_amp| ≤ N(a)μ for the constructed family
#print axioms ThermoBlowup.cInt_congr_res
#print axioms ThermoBlowup.rieszP_congr_res
#print axioms ThermoBlowup.redInv_congr_res
#print axioms ThermoBlowup.amp_scale_abstract
#print axioms ThermoBlowup.pow_mul_exp_neg_le
#print axioms ThermoBlowup.amp_small
#print axioms ThermoBlowup.core_sqrt_ge
#print axioms ThermoBlowup.amp_scale_arith
#print axioms ThermoBlowup.norm_ge_sub
#print axioms ThermoBlowup.coupledLin_profile_congr
#print axioms ThermoBlowup.toH_norm_eq
#print axioms ThermoBlowup.amp_scale_glue
#print axioms ThermoBlowup.ampv4_scale_family
-- -- ampv4:coretrace: the core trace estimate for the coupled operator
#print axioms ThermoBlowup.interval_cs_norm
#print axioms ThermoBlowup.exists_sq_le_avg
#print axioms ThermoBlowup.core_flux
#print axioms ThermoBlowup.trace_scalar
#print axioms ThermoBlowup.eq_at_zero_of_ae
#print axioms ThermoBlowup.interval_sq_ouRep_le
#print axioms ThermoBlowup.coupled_fuel_classical_forced
#print axioms ThermoBlowup.exp_le_two_of_le_half
#print axioms ThermoBlowup.coupled_trace
-- -- ampv4:theorem: the physical normalization, the dual row and ‖G‖ ≤ βN(a)
#print axioms ThermoBlowup.rank_one_dual
#print axioms ThermoBlowup.amp_normal_glue
#print axioms ThermoBlowup.norm_toLp_real_gw
#print axioms ThermoBlowup.integral_gw_le
#print axioms ThermoBlowup.integral_sq_gw_le_const
#print axioms ThermoBlowup.ampv4_family_G_upper
#print axioms ThermoBlowup.norm_le_add_sub
#print axioms ThermoBlowup.amp_normal_arith
#print axioms ThermoBlowup.phi_norm_arith
#print axioms ThermoBlowup.le_mul_of_le_mul_of_le
#print axioms ThermoBlowup.profE_continuous
#print axioms ThermoBlowup.profEF_continuous
#print axioms ThermoBlowup.ampv4_normal_family
-- -- agmonv4 (helper Task E, M0): the joint kernel identification
#print axioms ThermoBlowup.AgmonScalar.measurable_avgFun
#print axioms ThermoBlowup.AgmonScalar.norm_avgFun_le
#print axioms ThermoBlowup.AgmonScalar.memLp_avgFun
#print axioms ThermoBlowup.AgmonScalar.inner_avgLp
#print axioms ThermoBlowup.AgmonScalar.avg_sub_bound
#print axioms ThermoBlowup.AgmonScalar.epsN_pos
#print axioms ThermoBlowup.AgmonScalar.epsN_le_one
#print axioms ThermoBlowup.AgmonScalar.tendsto_epsN
#print axioms ThermoBlowup.AgmonScalar.tendsto_inner_avg
#print axioms ThermoBlowup.AgmonScalar.integrableOn_exp_abs
#print axioms ThermoBlowup.AgmonScalar.exp_sq
#print axioms ThermoBlowup.AgmonScalar.ouW_mul_exp
#print axioms ThermoBlowup.AgmonScalar.mul_le_sq_add_sq
#print axioms ThermoBlowup.AgmonScalar.transfer_sq
#print axioms ThermoBlowup.AgmonScalar.setIntegral_ouMeasure_Ioi
#print axioms ThermoBlowup.AgmonScalar.ScalarData.norm_inner_avg_col_le
#print axioms ThermoBlowup.AgmonScalar.ScalarData.tendsto_inner_avg_col
#print axioms ThermoBlowup.AgmonScalar.ScalarData.aesm_inner_avg_col
#print axioms ThermoBlowup.AgmonScalar.ScalarData.aesm_kernel_row
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_integrand_bound
#print axioms ThermoBlowup.AgmonScalar.ScalarData.integrableOn_kernel_bound
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_bound''
#print axioms ThermoBlowup.AgmonScalar.ScalarData.integrableOn_kernel_mul
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_repr
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_integral_repr
#print axioms ThermoBlowup.AgmonScalar.ScalarData.integrableOn_kernel_row_sq
#print axioms ThermoBlowup.AgmonScalar.ScalarData.row_ae_eq
#print axioms ThermoBlowup.AgmonScalar.ScalarData.row_norm_sq_ae
#print axioms ThermoBlowup.AgmonScalar.ScalarData.col_norm_sq_ae
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_row_bound
#print axioms ThermoBlowup.AgmonScalar.ScalarData.kernel_col_bound
-- -- agmonv4:physical (helper Task E, M1)
#print axioms ThermoBlowup.AgmonScalar.exp_tail_le
#print axioms ThermoBlowup.AgmonScalar.integral_exp_abs_le
#print axioms ThermoBlowup.AgmonScalar.gauss_absorb
#print axioms ThermoBlowup.AgmonScalar.integral_mul_le_sqrt
#print axioms ThermoBlowup.AgmonScalar.prepared_arith
#print axioms ThermoBlowup.AgmonScalar.ScalarData.ouRep_inv_eq
#print axioms ThermoBlowup.AgmonScalar.ScalarData.physical_compact
#print axioms ThermoBlowup.AgmonScalar.ScalarData.physical_tail
#print axioms ThermoBlowup.AgmonScalar.ScalarData.physical_bound
#print axioms ThermoBlowup.AgmonScalar.ScalarData.physical_prepared
#print axioms ThermoBlowup.AgmonScalar.thermal_op
#print axioms ThermoBlowup.AgmonScalar.thermal_inv_eq
#print axioms ThermoBlowup.AgmonScalar.physical_bound_thermal
#print axioms ThermoBlowup.AgmonScalar.physical_prepared_thermal
-- -- agmonv4:coupled, the coupled resolvent (helper Task E, M2)
#print axioms ThermoBlowup.AgmonScalar.ScalarData.inv_left
#print axioms ThermoBlowup.AgmonScalar.mulOp_fun_zero
#print axioms ThermoBlowup.AgmonScalar.reactOp_apply
#print axioms ThermoBlowup.AgmonScalar.norm_reactOp_le
#print axioms ThermoBlowup.AgmonScalar.pinner_add_left
#print axioms ThermoBlowup.AgmonScalar.pinner_add_right
#print axioms ThermoBlowup.AgmonScalar.pinner_sub_left
#print axioms ThermoBlowup.AgmonScalar.pinner_sub_right
#print axioms ThermoBlowup.AgmonScalar.pinner_smul_left
#print axioms ThermoBlowup.AgmonScalar.pinner_smul_right
#print axioms ThermoBlowup.AgmonScalar.pinner_conj
#print axioms ThermoBlowup.AgmonScalar.pinner_ext
#print axioms ThermoBlowup.AgmonScalar.pinner_reactOp
#print axioms ThermoBlowup.AgmonScalar.norm_pinner_le
#print axioms ThermoBlowup.AgmonScalar.CoupledData.K_nonneg
#print axioms ThermoBlowup.AgmonScalar.CoupledData.norm_M_le
#print axioms ThermoBlowup.AgmonScalar.CoupledData.norm_MT_le
#print axioms ThermoBlowup.AgmonScalar.CoupledData.pinner_M
#print axioms ThermoBlowup.AgmonScalar.CoupledData.isOpen_U
#print axioms ThermoBlowup.AgmonScalar.CoupledData.good_of_mem_U
#print axioms ThermoBlowup.AgmonScalar.CoupledData.Good.pos
#print axioms ThermoBlowup.AgmonScalar.CoupledData.Good.d0
#print axioms ThermoBlowup.AgmonScalar.CoupledData.Good.d1
#print axioms ThermoBlowup.AgmonScalar.CoupledData.Good.K_le
#print axioms ThermoBlowup.AgmonScalar.CoupledData.R0_apply
#print axioms ThermoBlowup.AgmonScalar.CoupledData.R0adj_apply
#print axioms ThermoBlowup.AgmonScalar.CoupledData.norm_prodMap_le
#print axioms ThermoBlowup.AgmonScalar.CoupledData.norm_R0_le
#print axioms ThermoBlowup.AgmonScalar.CoupledData.norm_R0adj_le
#print axioms ThermoBlowup.AgmonScalar.CoupledData.pinner_R0
#print axioms ThermoBlowup.AgmonScalar.CoupledData.norm_small
#print axioms ThermoBlowup.AgmonScalar.CoupledData.isUnit_one_sub
#print axioms ThermoBlowup.AgmonScalar.CoupledData.isUnit_S
#print axioms ThermoBlowup.AgmonScalar.CoupledData.isUnit_Sadj
#print axioms ThermoBlowup.AgmonScalar.CoupledData.inverse_expand
#print axioms ThermoBlowup.AgmonScalar.CoupledData.inv_expand
#print axioms ThermoBlowup.AgmonScalar.CoupledData.adj_expand
#print axioms ThermoBlowup.AgmonScalar.CoupledData.norm_le_of_fixed
#print axioms ThermoBlowup.AgmonScalar.CoupledData.inv_norm
#print axioms ThermoBlowup.AgmonScalar.CoupledData.pinner_inv
#print axioms ThermoBlowup.AgmonScalar.CoupledData.commonOp_split
#print axioms ThermoBlowup.AgmonScalar.CoupledData.lin_apply
#print axioms ThermoBlowup.AgmonScalar.CoupledData.mem_dom
#print axioms ThermoBlowup.AgmonScalar.CoupledData.lin_R0
#print axioms ThermoBlowup.AgmonScalar.CoupledData.isResolventOn_good
#print axioms ThermoBlowup.AgmonScalar.CoupledData.isResolventOn_U
#print axioms ThermoBlowup.AgmonScalar.CoupledData.hasDerivAt_of_factor_smul
#print axioms ThermoBlowup.AgmonScalar.CoupledData.eventually_U_half
#print axioms ThermoBlowup.AgmonScalar.CoupledData.continuousAt_inv
#print axioms ThermoBlowup.AgmonScalar.CoupledData.hasDerivAt_inv
#print axioms ThermoBlowup.AgmonScalar.CoupledData.hasDerivAt_neg_sq
#print axioms ThermoBlowup.AgmonScalar.CoupledData.hasDerivAt_deriv_inv
#print axioms ThermoBlowup.AgmonScalar.CoupledData.agmonv4_coupled_operator
-- -- agmonv4:coupled, the matrix kernel (helper Task E, M2)
#print axioms ThermoBlowup.AgmonScalar.wI_nonneg
#print axioms ThermoBlowup.AgmonScalar.psi_agmon
#print axioms ThermoBlowup.AgmonScalar.norm_Etr_sq
#print axioms ThermoBlowup.AgmonScalar.Etr_mult
#print axioms ThermoBlowup.AgmonScalar.Etr_le_wI
#print axioms ThermoBlowup.AgmonScalar.weighted_of_trunc
#print axioms ThermoBlowup.AgmonScalar.inner_le_weighted
#print axioms ThermoBlowup.AgmonScalar.Etr_wb
#print axioms ThermoBlowup.AgmonScalar.sqrt_bound
#print axioms ThermoBlowup.AgmonScalar.pinner_cin_left
#print axioms ThermoBlowup.AgmonScalar.pinner_cin_right
#print axioms ThermoBlowup.AgmonScalar.pinner_eq_sum
#print axioms ThermoBlowup.AgmonScalar.norm_cpr_le
#print axioms ThermoBlowup.AgmonScalar.norm_cin
#print axioms ThermoBlowup.AgmonScalar.cpr_cin_self
#print axioms ThermoBlowup.AgmonScalar.cpr_cin_ne
#print axioms ThermoBlowup.AgmonScalar.norm_le_of_cpr
#print axioms ThermoBlowup.AgmonScalar.cpr_E2
#print axioms ThermoBlowup.AgmonScalar.E2_cin
#print axioms ThermoBlowup.AgmonScalar.E2_react
#print axioms ThermoBlowup.AgmonScalar.weighted_of_trunc2
#print axioms ThermoBlowup.AgmonScalar.cz_nonneg
#print axioms ThermoBlowup.AgmonScalar.rq_nonneg
#print axioms ThermoBlowup.AgmonScalar.rq_sq
#print axioms ThermoBlowup.AgmonScalar.CoupledData.Good.dc
#print axioms ThermoBlowup.AgmonScalar.CoupledData.cpr_R0
#print axioms ThermoBlowup.AgmonScalar.CoupledData.cpr_R0adj
#print axioms ThermoBlowup.AgmonScalar.CoupledData.pinner_MT
#print axioms ThermoBlowup.AgmonScalar.CoupledData.pinner_inv'
#print axioms ThermoBlowup.AgmonScalar.CoupledData.E2_R0
#print axioms ThermoBlowup.AgmonScalar.CoupledData.E2_R0adj
#print axioms ThermoBlowup.AgmonScalar.CoupledData.E2_M
#print axioms ThermoBlowup.AgmonScalar.CoupledData.E2_MT
#print axioms ThermoBlowup.AgmonScalar.CoupledData.absorb
#print axioms ThermoBlowup.AgmonScalar.CoupledData.E2_inv
#print axioms ThermoBlowup.AgmonScalar.CoupledData.E2_adj
#print axioms ThermoBlowup.AgmonScalar.CoupledData.conjRep_zero'
#print axioms ThermoBlowup.AgmonScalar.CoupledData.inv_mem_form
#print axioms ThermoBlowup.AgmonScalar.CoupledData.cpr_cin_form
#print axioms ThermoBlowup.AgmonScalar.CoupledData.crow_spec
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ccol_spec
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ccol_mem_form
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel_eq
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel1_eq
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel2_eq
#print axioms ThermoBlowup.AgmonScalar.CoupledData.K_absorb
#print axioms ThermoBlowup.AgmonScalar.CoupledData.trunc_row
#print axioms ThermoBlowup.AgmonScalar.CoupledData.trunc_col
#print axioms ThermoBlowup.AgmonScalar.CoupledData.trunc_crow
#print axioms ThermoBlowup.AgmonScalar.CoupledData.trunc_Mcol
#print axioms ThermoBlowup.AgmonScalar.CoupledData.trunc_ccol
#print axioms ThermoBlowup.AgmonScalar.CoupledData.pinner_le_weighted
#print axioms ThermoBlowup.AgmonScalar.CoupledData.arith0
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel_bound
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel1_bound
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel2_bound
#print axioms ThermoBlowup.AgmonScalar.CoupledData.crow1_spec
#print axioms ThermoBlowup.AgmonScalar.CoupledData.crow2_spec
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ccol1_spec
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ccol2_spec
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ccol_weighted
#print axioms ThermoBlowup.AgmonScalar.CoupledData.crow_weighted
#print axioms ThermoBlowup.AgmonScalar.CoupledData.pinner_eq_integral
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel_identity
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel1_identity
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel2_identity
-- -- agmonv4:coupled, kernel representation and spectral derivatives (helper Task E, M2)
#print axioms ThermoBlowup.AgmonScalar.norm_inner_avg_le
#print axioms ThermoBlowup.AgmonScalar.integrand_bound
#print axioms ThermoBlowup.AgmonScalar.tendsto_avg_kernel
#print axioms ThermoBlowup.AgmonScalar.CoupledData.adj_mem_form'
#print axioms ThermoBlowup.AgmonScalar.CoupledData.repr_of_cols
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel_repr
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel1_repr
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel2_repr
#print axioms ThermoBlowup.AgmonScalar.CoupledData.adj_norm
#print axioms ThermoBlowup.AgmonScalar.CoupledData.inv_identity
#print axioms ThermoBlowup.AgmonScalar.CoupledData.inv_comm
#print axioms ThermoBlowup.AgmonScalar.CoupledData.adj_identity
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ccol_transfer
#print axioms ThermoBlowup.AgmonScalar.CoupledData.crow_transfer
#print axioms ThermoBlowup.AgmonScalar.CoupledData.ckernel_sub
#print axioms ThermoBlowup.AgmonScalar.CoupledData.continuous_pinner_left
#print axioms ThermoBlowup.AgmonScalar.CoupledData.continuous_pinner_right
#print axioms ThermoBlowup.AgmonScalar.CoupledData.continuousAt_crow
#print axioms ThermoBlowup.AgmonScalar.CoupledData.continuousAt_ccol
#print axioms ThermoBlowup.AgmonScalar.CoupledData.hasDerivAt_ckernel
#print axioms ThermoBlowup.AgmonScalar.CoupledData.hasDerivAt_ckernel1
#print axioms ThermoBlowup.AgmonScalar.CoupledData.deriv_ckernel
#print axioms ThermoBlowup.AgmonScalar.CoupledData.agmonv4_coupled_kernel
-- -- agmonv4:coupled, prepared point rows (helper Task E, M3)
#print axioms ThermoBlowup.AgmonScalar.tailOp_ae
#print axioms ThermoBlowup.AgmonScalar.norm_tailOp_le
#print axioms ThermoBlowup.AgmonScalar.inner_le_weighted_tail
#print axioms ThermoBlowup.AgmonScalar.CoupledData.cpr_tail2
#print axioms ThermoBlowup.AgmonScalar.CoupledData.tail_bound
#print axioms ThermoBlowup.AgmonScalar.CoupledData.compact_pt
#print axioms ThermoBlowup.AgmonScalar.CoupledData.prepared_point_abs
#print axioms ThermoBlowup.AgmonScalar.CoupledData.prep_arith
#print axioms ThermoBlowup.AgmonScalar.CoupledData.prepared_point
#print axioms ThermoBlowup.AgmonScalar.CoupledData.prepared_pin
#print axioms ThermoBlowup.AgmonScalar.CoupledData.norm_pair_le
#print axioms ThermoBlowup.AgmonScalar.CoupledData.prepared_fuel
#print axioms ThermoBlowup.AgmonScalar.CoupledData.y0_combine
#print axioms ThermoBlowup.AgmonScalar.CoupledData.prepared_Y0
#print axioms ThermoBlowup.AgmonScalar.CoupledData.mem_U_of_arg
-- -- ampv4:theorem, realness: conjugation on the Gaussian space and the real coupled operator
#print axioms ThermoBlowup.Lp_star_ae
#print axioms ThermoBlowup.Lp_star_add
#print axioms ThermoBlowup.Lp_star_smul
#print axioms ThermoBlowup.Lp_star_zero
#print axioms ThermoBlowup.Lp_norm_star
#print axioms ThermoBlowup.repr_star
#print axioms ThermoBlowup.star_mem_ouDomain
#print axioms ThermoBlowup.star_mem_formDomain
#print axioms ThermoBlowup.coe_starDom
#print axioms ThermoBlowup.ouGen_star
#print axioms ThermoBlowup.mulOp_star
#print axioms ThermoBlowup.Mult.op_star
#print axioms ThermoBlowup.conj_thetaC
#print axioms ThermoBlowup.hermOp_lamUnit_star
#print axioms ThermoBlowup.commonOp_star
#print axioms ThermoBlowup.couplingOp_star
#print axioms ThermoBlowup.Prod_Lp_star_add
#print axioms ThermoBlowup.Prod_Lp_star_smul
#print axioms ThermoBlowup.coe_starProdDom
#print axioms ThermoBlowup.coupledOp_star
#print axioms ThermoBlowup.ouRep_star
#print axioms ThermoBlowup.amp_phi_real
-- -- ampoverlapv4:gamma for the constructed family (matching velocities)
#print axioms ThermoBlowup.ColdFamily.mu_curve_sharp
#print axioms ThermoBlowup.vErr_tendsto
#print axioms ThermoBlowup.fixedCut_sharp
#print axioms ThermoBlowup.famA_velocity_tendsto
#print axioms ThermoBlowup.famA_tendsto_atTop
#print axioms ThermoBlowup.famMu_velocity_tendsto
#print axioms ThermoBlowup.famGamma_ratio_tendsto
-- -- directv4:lem:adj, the regularity step (adjoint eigenrows are classical)
#print axioms ThermoBlowup.row_riesz
#print axioms ThermoBlowup.ouGen_adjoint
#print axioms ThermoBlowup.ouGen_zero'
#print axioms ThermoBlowup.row_adjoint_eqs
#print axioms ThermoBlowup.exists_support_window
#print axioms ThermoBlowup.testU_hasDerivAt
#print axioms ThermoBlowup.testU_eq_zero
#print axioms ThermoBlowup.testU_classical
#print axioms ThermoBlowup.adj_setIntegral_window
#print axioms ThermoBlowup.adj_fuel_flux
#print axioms ThermoBlowup.adj_fuel_classical
#print axioms ThermoBlowup.adjoint_row_classical
-- -- left eigenrows of Riesz projections, real rows
#print axioms ThermoBlowup.row_eigen_of_rank_one
#print axioms ThermoBlowup.row_resolvent
#print axioms ThermoBlowup.row_rieszP_of_eigen
#print axioms ThermoBlowup.row_unique
#print axioms ThermoBlowup.conjRow_apply
#print axioms ThermoBlowup.coupled_row_real
#print axioms ThermoBlowup.row_density_real
-- -- directv4:hyp:E for the actual amplitude row
#print axioms ThermoBlowup.ampv4_row_family
#print axioms ThermoBlowup.lam_le_one_arith
-- -- the actual amplitude row data and its qualitative tail bounds
#print axioms ThermoBlowup.ampRowData_exists
#print axioms ThermoBlowup.hasDerivAt_re
#print axioms ThermoBlowup.profile_far_bounds
#print axioms ThermoBlowup.re_real_mul
#print axioms ThermoBlowup.ampRow_tail
-- -- ampoverlapv4:overlap, the Gaussian overlap I₀ for the constructed family
#print axioms ThermoBlowup.gauss_nu_le
#print axioms ThermoBlowup.gauss_nu_sq_le
#print axioms ThermoBlowup.overlap_abstract
#print axioms ThermoBlowup.overlap_I0_family
#print axioms ThermoBlowup.poly_exp_quarter_tendsto
#print axioms ThermoBlowup.overlap_I0_tendsto
-- interframev4:kernel (helper Task F, M1): weak derivative, thermal symmetry, kernels, bounds, frame identity
#print axioms ThermoBlowup.AgmonScalar.inv_ouW_le
#print axioms ThermoBlowup.AgmonScalar.continuous_inv_ouW
#print axioms ThermoBlowup.AgmonScalar.memLp_ivFun
#print axioms ThermoBlowup.AgmonScalar.intervalIntegral_congr_ou
#print axioms ThermoBlowup.AgmonScalar.inner_ivFun
#print axioms ThermoBlowup.AgmonScalar.tendsto_ivIntegral
#print axioms ThermoBlowup.AgmonScalar.intervalIntegrable_mul_Lp
#print axioms ThermoBlowup.AgmonScalar.norm_dPart_sub_sq
#print axioms ThermoBlowup.AgmonScalar.norm_dPart_sq
#print axioms ThermoBlowup.AgmonScalar.cauchySeq_dPart
#print axioms ThermoBlowup.AgmonScalar.tendsto_wDer
#print axioms ThermoBlowup.AgmonScalar.norm_wDer_sq
#print axioms ThermoBlowup.AgmonScalar.wDer_ouDomain
#print axioms ThermoBlowup.AgmonScalar.wDer_nice
#print axioms ThermoBlowup.AgmonScalar.tendsto_hTrunc
#print axioms ThermoBlowup.AgmonScalar.wDer_ftc
#print axioms ThermoBlowup.AgmonScalar.ae_eq_of_intervalIntegral_eq
#print axioms ThermoBlowup.AgmonScalar.intervalIntegrable_Lp
#print axioms ThermoBlowup.AgmonScalar.wDer_mul_ae
#print axioms ThermoBlowup.AgmonScalar.ouRep_sum_hermite
#print axioms ThermoBlowup.AgmonScalar.Nice.moment_bound
#print axioms ThermoBlowup.AgmonScalar.norm_sq_sum_hermite
#print axioms ThermoBlowup.AgmonScalar.formNormSq_sum_hermite
#print axioms ThermoBlowup.AgmonScalar.ouRep_hTrunc_sub
#print axioms ThermoBlowup.AgmonScalar.moment_block
#print axioms ThermoBlowup.AgmonScalar.tendsto_momTrunc
#print axioms ThermoBlowup.AgmonScalar.tendsto_momLp
#print axioms ThermoBlowup.AgmonScalar.momLp_ae
#print axioms ThermoBlowup.AgmonScalar.Nice.conj
#print axioms ThermoBlowup.AgmonScalar.Nice.ibp_moment
#print axioms ThermoBlowup.AgmonScalar.inner_eq_of_ae
#print axioms ThermoBlowup.AgmonScalar.inner_dilOp_form
#print axioms ThermoBlowup.AgmonScalar.inner_ouGen_symm
#print axioms ThermoBlowup.AgmonScalar.ScalarData.Good.conj
#print axioms ThermoBlowup.AgmonScalar.thermal_adjoint
#print axioms ThermoBlowup.AgmonScalar.thermal_row_eq_col
#print axioms ThermoBlowup.AgmonScalar.ScalarData.col_weighted_sq
#print axioms ThermoBlowup.AgmonScalar.ScalarData.col_deriv_weighted
#print axioms ThermoBlowup.AgmonScalar.norm_conj_eq
#print axioms ThermoBlowup.AgmonScalar.thermal_row_form
#print axioms ThermoBlowup.AgmonScalar.thermal_row_M0
#print axioms ThermoBlowup.AgmonScalar.thermal_row_M1
#print axioms ThermoBlowup.AgmonScalar.exp_quarter_mul
#print axioms ThermoBlowup.AgmonScalar.thermalPhys_eq
#print axioms ThermoBlowup.AgmonScalar.thermalPhysD_eq
#print axioms ThermoBlowup.AgmonScalar.thermalPhys_dil_eq
#print axioms ThermoBlowup.AgmonScalar.thermalG_ftc
#print axioms ThermoBlowup.AgmonScalar.thermalPhys_ftc
#print axioms ThermoBlowup.AgmonScalar.ouRep_eq_conjRep
#print axioms ThermoBlowup.AgmonScalar.integral_ouMeasure_complex
#print axioms ThermoBlowup.AgmonScalar.thermal_phys_repr
#print axioms ThermoBlowup.AgmonScalar.thermal_dil_repr
#print axioms ThermoBlowup.AgmonScalar.one_add_pow_le_exp
#print axioms ThermoBlowup.AgmonScalar.poly_absorb
#print axioms ThermoBlowup.AgmonScalar.frameKernel_eq
#print axioms ThermoBlowup.AgmonScalar.frameKernel_norm_sq
#print axioms ThermoBlowup.AgmonScalar.frameQ_bound
#print axioms ThermoBlowup.AgmonScalar.aesm_frameQ
#print axioms ThermoBlowup.AgmonScalar.frameQ_master
#print axioms ThermoBlowup.AgmonScalar.frameKernel_global
#print axioms ThermoBlowup.AgmonScalar.frameKernel_weighted
#print axioms ThermoBlowup.AgmonScalar.frameKernel_separated
#print axioms ThermoBlowup.AgmonScalar.frameKernel_compact
#print axioms ThermoBlowup.AgmonScalar.thermalGD_weighted
#print axioms ThermoBlowup.AgmonScalar.normC_re
#print axioms ThermoBlowup.AgmonScalar.normC_ne
#print axioms ThermoBlowup.AgmonScalar.norm_normC
#print axioms ThermoBlowup.AgmonScalar.good_normC
#print axioms ThermoBlowup.AgmonScalar.dilResolvent_ouDomain
#print axioms ThermoBlowup.AgmonScalar.dilK_ouDomain
#print axioms ThermoBlowup.AgmonScalar.frameOp_ouDomain
#print axioms ThermoBlowup.AgmonScalar.frameOp_eq_frameB
#print axioms ThermoBlowup.AgmonScalar.integrableOn_phys_mul
#print axioms ThermoBlowup.AgmonScalar.integrableOn_dil_mul
#print axioms ThermoBlowup.AgmonScalar.frame_identity
-- interframev4:prepared (helper Task F, M2)
#print axioms ThermoBlowup.AgmonScalar.mul_exp_neg_le
#print axioms ThermoBlowup.AgmonScalar.ScalarData.prepared_frame
-- nativesectorv4:green (helper Task F, M3): the Robin problem, its Green kernel and the native bounds
#print axioms ThermoBlowup.SectorGreen.cmul_memLp
#print axioms ThermoBlowup.SectorGreen.cmulOp_ae
#print axioms ThermoBlowup.SectorGreen.Robin.W₀_pos
#print axioms ThermoBlowup.SectorGreen.Robin.measurable_density
#print axioms ThermoBlowup.SectorGreen.Robin.μ₂_ac
#print axioms ThermoBlowup.SectorGreen.Robin.μ₁_ac
#print axioms ThermoBlowup.SectorGreen.Robin.integral_μ₂
#print axioms ThermoBlowup.SectorGreen.Robin.integrable_μ₂_iff
#print axioms ThermoBlowup.SectorGreen.Robin.dw_add
#print axioms ThermoBlowup.SectorGreen.Robin.fn_add
#print axioms ThermoBlowup.SectorGreen.Robin.bv_add
#print axioms ThermoBlowup.SectorGreen.Robin.dw_smul
#print axioms ThermoBlowup.SectorGreen.Robin.fn_smul
#print axioms ThermoBlowup.SectorGreen.Robin.bv_smul
#print axioms ThermoBlowup.SectorGreen.Robin.inner_H
#print axioms ThermoBlowup.SectorGreen.Robin.norm_H_sq
#print axioms ThermoBlowup.SectorGreen.Robin.μ₁_restrict_Ioc
#print axioms ThermoBlowup.SectorGreen.Robin.μ₁_Ioc_ne_top
#print axioms ThermoBlowup.SectorGreen.Robin.integrableOn_dw
#print axioms ThermoBlowup.SectorGreen.Robin.integrable_fn_sq
#print axioms ThermoBlowup.SectorGreen.Robin.integrableOn_fn
#print axioms ThermoBlowup.SectorGreen.Robin.inner_e₃
#print axioms ThermoBlowup.SectorGreen.Robin.memLp_e₁
#print axioms ThermoBlowup.SectorGreen.Robin.inner_e₁
#print axioms ThermoBlowup.SectorGreen.Robin.memLp_e₂
#print axioms ThermoBlowup.SectorGreen.Robin.inner_e₂
#print axioms ThermoBlowup.SectorGreen.Robin.ell_apply
#print axioms ThermoBlowup.SectorGreen.Robin.isClosed_V
#print axioms ThermoBlowup.SectorGreen.Robin.intervalIntegrable_dw
#print axioms ThermoBlowup.SectorGreen.Robin.intervalIntegrable_fn
#print axioms ThermoBlowup.SectorGreen.Robin.rep_L
#print axioms ThermoBlowup.SectorGreen.Robin.rep_sub
#print axioms ThermoBlowup.SectorGreen.Robin.continuousOn_rep
#print axioms ThermoBlowup.SectorGreen.Robin.fn_ae_rep
#print axioms ThermoBlowup.SectorGreen.Robin.μ₁_Ioc_ne_top'
#print axioms ThermoBlowup.SectorGreen.Robin.μ₁_restrict_Ioc'
#print axioms ThermoBlowup.SectorGreen.Robin.inner_eI
#print axioms ThermoBlowup.SectorGreen.Robin.norm_eI
#print axioms ThermoBlowup.SectorGreen.Robin.norm_rep_sub_le
#print axioms ThermoBlowup.SectorGreen.Robin.norm_rep_le
#print axioms ThermoBlowup.SectorGreen.Robin.evL_apply
#print axioms ThermoBlowup.SectorGreen.rotated_bounded_below
#print axioms ThermoBlowup.SectorGreen.rotated_lax_milgram
#print axioms ThermoBlowup.SectorGreen.Problem.measurable_mW
#print axioms ThermoBlowup.SectorGreen.Problem.norm_mW_le
#print axioms ThermoBlowup.SectorGreen.Problem.dw_opT
#print axioms ThermoBlowup.SectorGreen.Problem.fn_opT
#print axioms ThermoBlowup.SectorGreen.Problem.bv_opT
#print axioms ThermoBlowup.SectorGreen.Problem.integrable_W_mul
#print axioms ThermoBlowup.SectorGreen.Problem.inner_opM
#print axioms ThermoBlowup.SectorGreen.Problem.form_eq
#print axioms ThermoBlowup.SectorGreen.Problem.re_inner_opM
#print axioms ThermoBlowup.SectorGreen.Problem.re_form_ge
#print axioms ThermoBlowup.SectorGreen.Problem.cmin_pos
#print axioms ThermoBlowup.SectorGreen.Problem.coercive
#print axioms ThermoBlowup.SectorGreen.Problem.inner_opA
#print axioms ThermoBlowup.SectorGreen.Problem.opA_coercive
#print axioms ThermoBlowup.SectorGreen.Problem.opA_bij
#print axioms ThermoBlowup.SectorGreen.Problem.green_spec
#print axioms ThermoBlowup.SectorGreen.Problem.green_unique
#print axioms ThermoBlowup.SectorGreen.Problem.norm_components_le
#print axioms ThermoBlowup.SectorGreen.Problem.norm_rep_le_norm
#print axioms ThermoBlowup.SectorGreen.Problem.norm_green_le
#print axioms ThermoBlowup.SectorGreen.tri_fubini
#print axioms ThermoBlowup.SectorGreen.integral_primitive
#print axioms ThermoBlowup.SectorGreen.prod_rule
#print axioms ThermoBlowup.SectorGreen.Robin.intervalIntegral_congr_μ₁
#print axioms ThermoBlowup.SectorGreen.Robin.memLp_fn_μ₁
#print axioms ThermoBlowup.SectorGreen.Robin.mem_V_of_ae
#print axioms ThermoBlowup.SectorGreen.Robin.conjLp_ae
#print axioms ThermoBlowup.SectorGreen.Robin.rep_conjH
#print axioms ThermoBlowup.SectorGreen.Robin.conjH_mem
#print axioms ThermoBlowup.SectorGreen.Problem.form_conj_symm
#print axioms ThermoBlowup.SectorGreen.Problem.kernel_sub
#print axioms ThermoBlowup.SectorGreen.Problem.kernel_L
#print axioms ThermoBlowup.SectorGreen.Problem.kernel_weak
#print axioms ThermoBlowup.SectorGreen.Problem.kernel_symm
#print axioms ThermoBlowup.SectorGreen.Problem.norm_kernel_sub_le
#print axioms ThermoBlowup.SectorGreen.Problem.norm_kernel_sub_le'
#print axioms ThermoBlowup.SectorGreen.Problem.kernel_holder
#print axioms ThermoBlowup.SectorGreen.Problem.continuousOn_kernel
#print axioms ThermoBlowup.SectorGreen.Robin.integrable_W₀_sq
#print axioms ThermoBlowup.SectorGreen.Robin.norm_sq_μ₂
#print axioms ThermoBlowup.SectorGreen.Robin.ae_gt_L
#print axioms ThermoBlowup.SectorGreen.Robin.norm_rep_sub_le'
#print axioms ThermoBlowup.SectorGreen.Robin.setIntegral_rep_sq_le
#print axioms ThermoBlowup.SectorGreen.Robin.trace_local
#print axioms ThermoBlowup.SectorGreen.Robin.trace_far
#print axioms ThermoBlowup.SectorGreen.Robin.one_le_ell0
#print axioms ThermoBlowup.SectorGreen.Robin.anchored_trace
#print axioms ThermoBlowup.SectorGreen.Robin.memLp_mul_bdd
#print axioms ThermoBlowup.SectorGreen.Robin.dw_mulH
#print axioms ThermoBlowup.SectorGreen.Robin.fn_mulH
#print axioms ThermoBlowup.SectorGreen.Robin.bv_mulH
#print axioms ThermoBlowup.SectorGreen.Robin.rep_mulH
#print axioms ThermoBlowup.SectorGreen.Robin.mulH_mem
#print axioms ThermoBlowup.SectorGreen.Problem.re_green_le
#print axioms ThermoBlowup.SectorGreen.Problem.mE_pos
#print axioms ThermoBlowup.SectorGreen.Problem.green_energy
#print axioms ThermoBlowup.SectorGreen.Problem.kernel_core
#print axioms ThermoBlowup.SectorGreen.weighted_expand
#print axioms ThermoBlowup.SectorGreen.weighted_pointwise
#print axioms ThermoBlowup.SectorGreen.Weight.B_nonneg
#print axioms ThermoBlowup.SectorGreen.Weight.K_nonneg
#print axioms ThermoBlowup.SectorGreen.Weight.exp_le
#print axioms ThermoBlowup.SectorGreen.Weight.d_bound
#print axioms ThermoBlowup.SectorGreen.Weight.d_meas
#print axioms ThermoBlowup.SectorGreen.exp_two_mul_eq
#print axioms ThermoBlowup.SectorGreen.tested_identity
#print axioms ThermoBlowup.SectorGreen.Problem.re_ω_pos
#print axioms ThermoBlowup.SectorGreen.Problem.weighted_energy
#print axioms ThermoBlowup.SectorGreen.Native.W_eq
#print axioms ThermoBlowup.SectorGreen.Native.ν_pos
#print axioms ThermoBlowup.SectorGreen.Native.R_ge
#print axioms ThermoBlowup.SectorGreen.Native.R_pos
#print axioms ThermoBlowup.SectorGreen.Native.two_a_le_R
#print axioms ThermoBlowup.SectorGreen.Native.sqrtR_pos
#print axioms ThermoBlowup.SectorGreen.Native.κ_pos
#print axioms ThermoBlowup.SectorGreen.Native.κ_sq
#print axioms ThermoBlowup.SectorGreen.Native.xx_le_two
#print axioms ThermoBlowup.SectorGreen.Native.two_lt_xx
#print axioms ThermoBlowup.SectorGreen.Native.zeta_sq
#print axioms ThermoBlowup.SectorGreen.Native.zeta_norm
#print axioms ThermoBlowup.SectorGreen.Native.zeta_re
#print axioms ThermoBlowup.SectorGreen.Native.omega_norm
#print axioms ThermoBlowup.SectorGreen.Native.omega_re_eq
#print axioms ThermoBlowup.SectorGreen.Native.omega_re
#print axioms ThermoBlowup.SectorGreen.Native.omega_re_le_one
#print axioms ThermoBlowup.SectorGreen.Native.re_omega_z
#print axioms ThermoBlowup.SectorGreen.Native.re_omega_W
#print axioms ThermoBlowup.SectorGreen.Native.xsq_nonneg
#print axioms ThermoBlowup.SectorGreen.Native.Lam_ge
#print axioms ThermoBlowup.SectorGreen.Native.W₀_le_four_Lam
#print axioms ThermoBlowup.SectorGreen.Native.coerW
#print axioms ThermoBlowup.SectorGreen.Native.boundW
#print axioms ThermoBlowup.SectorGreen.Native.measurable_W₀
#print axioms ThermoBlowup.SectorGreen.Native.measurable_W
#print axioms ThermoBlowup.SectorGreen.Native.κsq_le_W₀
#print axioms ThermoBlowup.SectorGreen.Native.native_coercive
#print axioms ThermoBlowup.SectorGreen.Native.prob_L
#print axioms ThermoBlowup.SectorGreen.Native.native_green_weak
#print axioms ThermoBlowup.SectorGreen.Native.native_green_symm
#print axioms ThermoBlowup.SectorGreen.Native.native_green_continuous
#print axioms ThermoBlowup.SectorGreen.clampR_lo
#print axioms ThermoBlowup.SectorGreen.clampR_mid
#print axioms ThermoBlowup.SectorGreen.clampR_hi
#print axioms ThermoBlowup.SectorGreen.clampR_ge
#print axioms ThermoBlowup.SectorGreen.clampR_le
#print axioms ThermoBlowup.SectorGreen.continuous_clampR
#print axioms ThermoBlowup.SectorGreen.Native.γ_pos
#print axioms ThermoBlowup.SectorGreen.Native.γ_sq
#print axioms ThermoBlowup.SectorGreen.Native.γν_pos
#print axioms ThermoBlowup.SectorGreen.Native.xx_ηX
#print axioms ThermoBlowup.SectorGreen.Native.H_le_ηX
#print axioms ThermoBlowup.SectorGreen.Native.xx_lt_iff
#print axioms ThermoBlowup.SectorGreen.Native.le_xx_iff
#print axioms ThermoBlowup.SectorGreen.Native.xx_mono
#print axioms ThermoBlowup.SectorGreen.Native.xx_pos_of_ge
#print axioms ThermoBlowup.SectorGreen.Native.continuous_xx
#print axioms ThermoBlowup.SectorGreen.Native.hasDerivAt_xx
#print axioms ThermoBlowup.SectorGreen.Native.phi_low
#print axioms ThermoBlowup.SectorGreen.Native.paperWeight_eq_hot
#print axioms ThermoBlowup.SectorGreen.Native.paperWeight_eq_far
#print axioms ThermoBlowup.SectorGreen.Native.phi_nonneg
#print axioms ThermoBlowup.SectorGreen.Native.phi_le
#print axioms ThermoBlowup.SectorGreen.Native.measurable_pd
#print axioms ThermoBlowup.SectorGreen.Native.abs_pd_le
#print axioms ThermoBlowup.SectorGreen.Native.hasDerivAt_phi
#print axioms ThermoBlowup.SectorGreen.Native.arith_hot
#print axioms ThermoBlowup.SectorGreen.Native.arith_gauss
#print axioms ThermoBlowup.SectorGreen.Native.arith_gauss2
#print axioms ThermoBlowup.SectorGreen.Native.paper_condition
#print axioms ThermoBlowup.SectorGreen.Native.Ctr_pos
#print axioms ThermoBlowup.SectorGreen.Native.norm_frak
#print axioms ThermoBlowup.SectorGreen.Native.Cut.Lh
#print axioms ThermoBlowup.SectorGreen.Native.Cut.ZH
#print axioms ThermoBlowup.SectorGreen.Native.Cut.hH
#print axioms ThermoBlowup.SectorGreen.Native.Cut.Z_pos
#print axioms ThermoBlowup.SectorGreen.Native.W₀_ge_ch
#print axioms ThermoBlowup.SectorGreen.Native.Cut.ell_le
#print axioms ThermoBlowup.SectorGreen.Native.Cut.ty_le
#print axioms ThermoBlowup.SectorGreen.Native.h_le_ty
#print axioms ThermoBlowup.SectorGreen.Native.y_le_ty
#print axioms ThermoBlowup.SectorGreen.Native.mE_prob
#print axioms ThermoBlowup.SectorGreen.Native.native_anchored_trace
#print axioms ThermoBlowup.SectorGreen.Native.native_core
#print axioms ThermoBlowup.SectorGreen.Native.green_at
#print axioms ThermoBlowup.SectorGreen.Native.wgreen_mem
#print axioms ThermoBlowup.SectorGreen.Native.rep_wgreen
#print axioms ThermoBlowup.SectorGreen.Native.native_weighted_energy
#print axioms ThermoBlowup.SectorGreen.Native.native_hot
#print axioms ThermoBlowup.SectorGreen.Native.ηX_xx
#print axioms ThermoBlowup.SectorGreen.Native.two_le_xx
#print axioms ThermoBlowup.SectorGreen.Native.native_far
#print axioms ThermoBlowup.SectorGreen.Native.gauss_exponent
#print axioms ThermoBlowup.SectorGreen.Native.κ_ge
#print axioms ThermoBlowup.SectorGreen.Native.native_far_common
#print axioms ThermoBlowup.SectorGreen.exp_decay_integral
#print axioms ThermoBlowup.SectorGreen.mul_exp_neg_le_one
#print axioms ThermoBlowup.SectorGreen.sq_mul_exp_le
#print axioms ThermoBlowup.SectorGreen.gauss_tail
#print axioms ThermoBlowup.SectorGreen.three_region
#print axioms ThermoBlowup.SectorGreen.Native.Cut.xx_nonneg
#print axioms ThermoBlowup.SectorGreen.Native.gauge_le
#print axioms ThermoBlowup.SectorGreen.Native.Cut.ty_sub_le
#print axioms ThermoBlowup.SectorGreen.Native.Cut.P_ge
#print axioms ThermoBlowup.SectorGreen.Native.continuousOn_green
#print axioms ThermoBlowup.SectorGreen.Native.continuousOn_F
#print axioms ThermoBlowup.SectorGreen.Native.bound_core
#print axioms ThermoBlowup.SectorGreen.Native.bound_hot
#print axioms ThermoBlowup.SectorGreen.Native.xx_sub_two
#print axioms ThermoBlowup.SectorGreen.Native.bound_far
#print axioms ThermoBlowup.SectorGreen.Native.continuousOn_F2
#print axioms ThermoBlowup.SectorGreen.Native.sqrt_le_sq_mul
#print axioms ThermoBlowup.SectorGreen.Native.one_le_Ctr
#print axioms ThermoBlowup.SectorGreen.Native.sq_mul_exp
#print axioms ThermoBlowup.SectorGreen.Native.native_L1
#print axioms ThermoBlowup.SectorGreen.Native.native_L2
-- ampoverlapv4:Gfuel for the constructed family
#print axioms ThermoBlowup.cutZ_le_four_a
#print axioms ThermoBlowup.cold_dot_bound
#print axioms ThermoBlowup.gfuel_cold_abs
#print axioms ThermoBlowup.gfuel_D_bound
#print axioms ThermoBlowup.gfuel_Q_bound
#print axioms ThermoBlowup.gfuel_outer_abs
#print axioms ThermoBlowup.gfuel_mid_abs
#print axioms ThermoBlowup.gfuel_hot_abs
#print axioms ThermoBlowup.gfuel_family
-- ampv4:theorem, the normalization coefficient n = ψ_amp(G)
#print axioms ThermoBlowup.ampv4_normal_family_ext
-- ampoverlapv4:column and the overlap vector
#print axioms ThermoBlowup.ampRowCol_exists
#print axioms ThermoBlowup.colErr_norm
#print axioms ThermoBlowup.column_arith
#print axioms ThermoBlowup.col_final_arith
#print axioms ThermoBlowup.sqrt_poly_bound
#print axioms ThermoBlowup.gw_div_le
#print axioms ThermoBlowup.h0_bound
#print axioms ThermoBlowup.memLp_h0
#print axioms ThermoBlowup.sq_gw_le_M4
#print axioms ThermoBlowup.norm_toLp_le_M4
#print axioms ThermoBlowup.amp_column_family
#print axioms ThermoBlowup.amp_overlap_family
-- ampoverlapv4:positive for the constructed family (from AmpAdjDecomp)
#print axioms ThermoBlowup.amp_ratio_core
#print axioms ThermoBlowup.tendsto_poly_exp
#print axioms ThermoBlowup.amp_Z_tendsto
#print axioms ThermoBlowup.S_bounds
#print axioms ThermoBlowup.I0_lower
#print axioms ThermoBlowup.eps1_bound
#print axioms ThermoBlowup.eps1_div_I0
#print axioms ThermoBlowup.d1_bound
#print axioms ThermoBlowup.amp_positive_final
#print axioms ThermoBlowup.amp_positive_of_decomp
-- directv4:lem:adj, directv4:tail-growth and the flux identities for the actual amplitude row
#print axioms ThermoBlowup.rowODE_of_data
#print axioms ThermoBlowup.re_sq_integral_le
#print axioms ThermoBlowup.density_norm_le
#print axioms ThermoBlowup.RowODE.flux_v
#print axioms ThermoBlowup.RowODE.flux_u
#print axioms ThermoBlowup.rowGrowth_of_data
#print axioms ThermoBlowup.RowODE.flux_v_tail
-- directv4:actual in the form DirectHyp
#print axioms ThermoBlowup.P_large
#print axioms ThermoBlowup.log_cut_small
#print axioms ThermoBlowup.directHyp_family
-- directv4 hot lemmas (sigma, fuelhot, psiv-hot, hot) for the actual row
#print axioms ThermoBlowup.RowODE.eq_sigma
#print axioms ThermoBlowup.actual_fuelhot
#print axioms ThermoBlowup.hot_reaction_integral
#print axioms ThermoBlowup.actual_slope_hot
#print axioms ThermoBlowup.v_hot_int
#print axioms ThermoBlowup.actual_W_lower
#print axioms ThermoBlowup.actual_hot1
#print axioms ThermoBlowup.actual_hot_package
-- directv4:lem:strip for the actual row
#print axioms ThermoBlowup.actual_slope_strip
#print axioms ThermoBlowup.strip_ode
#print axioms ThermoBlowup.actual_strip_endpoint
#print axioms ThermoBlowup.actual_strip_variation
#print axioms ThermoBlowup.actual_strip_slope
#print axioms ThermoBlowup.actual_forcing_bound
#print axioms ThermoBlowup.strip_close_arith
#print axioms ThermoBlowup.actual_strip_close
-- directv4:lem:alpha for the actual row
#print axioms ThermoBlowup.actual_G2
#print axioms ThermoBlowup.actual_alpha
-- directv4:lem:cold for the actual row
#print axioms ThermoBlowup.RowODE.psi_volterra
#print axioms ThermoBlowup.RowODE.v_volterra
#print axioms ThermoBlowup.fuel_volterra
#print axioms ThermoBlowup.cold_row_bound_B
#print axioms ThermoBlowup.mu_coldK_le
#print axioms ThermoBlowup.actual_cold_lemma
-- directv4:thm:B(c) for the actual row (the direct inputs of ampadjv4)
#print axioms ThermoBlowup.actual_across_strip
#print axioms ThermoBlowup.sv_absorb
#print axioms ThermoBlowup.actual_direct_inputs
-- ampadjv4:theorem for the actual amplitude row of the constructed family (AmpAdjDecomp)
#print axioms ThermoBlowup.actual_cold_fuel
#print axioms ThermoBlowup.actual_cold_temp
#print axioms ThermoBlowup.actual_hot_u
#print axioms ThermoBlowup.decomp_clm
#print axioms ThermoBlowup.actual_ampadj_bounds
#print axioms ThermoBlowup.coef_conditions
#print axioms ThermoBlowup.FinHyp.final_sizes
#print axioms ThermoBlowup.lp_decomp
#print axioms ThermoBlowup.actual_decomp_core
#print axioms ThermoBlowup.final_constant
#print axioms ThermoBlowup.actual_decomp
#print axioms ThermoBlowup.ampAdjDecomp_holds
-- ampoverlapv4:positive for the constructed family, unconditional
#print axioms ThermoBlowup.amp_positive_family
-- directv4:cor:239 for the amplitude row of the constructed family (the burning row bound)
#print axioms ThermoBlowup.actual_W_hot
#print axioms ThermoBlowup.actual_hot2
#print axioms ThermoBlowup.hot_moment_le
#print axioms ThermoBlowup.gw_tail_two
#print axioms ThermoBlowup.actual_hot_piece
#print axioms ThermoBlowup.burn_cold
#print axioms ThermoBlowup.burn_strip
#print axioms ThermoBlowup.burn_split
#print axioms ThermoBlowup.actual_burning
#print axioms ThermoBlowup.FinHyp.SvB_le
#print axioms ThermoBlowup.C2_small
#print axioms ThermoBlowup.FinHyp.C2SvB_le
#print axioms ThermoBlowup.FinHyp.SgB_le
#print axioms ThermoBlowup.FinHyp.Kbar_le
#print axioms ThermoBlowup.Tc_arith
#print axioms ThermoBlowup.Ts_arith
#print axioms ThermoBlowup.Th_arith
#print axioms ThermoBlowup.actual_burning_core
#print axioms ThermoBlowup.burn_constant
#print axioms ThermoBlowup.amp_burning_family
-- the weak (stable) central row of the constructed family: data
#print axioms ThermoBlowup.Lp_star_star'
#print axioms ThermoBlowup.Prod_Lp_star_star
#print axioms ThermoBlowup.real_eigvec_rank_one
#print axioms ThermoBlowup.weakRow_tail
#print axioms ThermoBlowup.weakRowODE_of_data
#print axioms ThermoBlowup.weakRowGrowth_of_data
#print axioms ThermoBlowup.weakRowData_exists
-- directv4:lem:Xlow and directv4:thm:B(b) for a row (the direct inputs without the cold lemma)
#print axioms ThermoBlowup.burning_from_inputs
#print axioms ThermoBlowup.exp_five_halves_le
#print axioms ThermoBlowup.weak_Xlow
#print axioms ThermoBlowup.weak_direct_inputs
-- sizes of the weak row under FinHyp
#print axioms ThermoBlowup.FinHyp.lamS_le
#print axioms ThermoBlowup.FinHyp.Xw_le
#print axioms ThermoBlowup.FinHyp.sqrt_am
#print axioms ThermoBlowup.FinHyp.Uw_le
#print axioms ThermoBlowup.FinHyp.Cw_le
#print axioms ThermoBlowup.FinHyp.SvW_le
#print axioms ThermoBlowup.FinHyp.KA4_le
#print axioms ThermoBlowup.FinHyp.SgbW_le
#print axioms ThermoBlowup.FinHyp.KbarW_le
#print axioms ThermoBlowup.FinHyp.thetaW
#print axioms ThermoBlowup.FinHyp.weak_nonneg
-- directv4:cor:239 for the weak row of the constructed family
#print axioms ThermoBlowup.TsW_arith
#print axioms ThermoBlowup.ThW_arith
#print axioms ThermoBlowup.weak_total
#print axioms ThermoBlowup.weak_burning_core
#print axioms ThermoBlowup.weak_lam_bound
#print axioms ThermoBlowup.Pstar_sq_le
#print axioms ThermoBlowup.finR_zero_eq
#print axioms ThermoBlowup.pow17_aux
#print axioms ThermoBlowup.pow1106_aux
#print axioms ThermoBlowup.weak_final_aux
#print axioms ThermoBlowup.weak_burning_family
-- uc8:weakrow for the weak row of the constructed family
#print axioms ThermoBlowup.cold_row_bound_x
#print axioms ThermoBlowup.weak_cold_u
#print axioms ThermoBlowup.weak_cold_v
#print axioms ThermoBlowup.monoB
#print axioms ThermoBlowup.coldv_factor
#print axioms ThermoBlowup.cold_u_from_psi
#print axioms ThermoBlowup.slope_arith
#print axioms ThermoBlowup.hot_slope_arith
#print axioms ThermoBlowup.hot_final_arith
#print axioms ThermoBlowup.expSq_half_one
#print axioms ThermoBlowup.FinHyp.Cv_le
#print axioms ThermoBlowup.FinHyp.Cu_le
#print axioms ThermoBlowup.FinHyp.weak_lam
#print axioms ThermoBlowup.coldv_final
#print axioms ThermoBlowup.coldu_final
#print axioms ThermoBlowup.u_from_sigma
#print axioms ThermoBlowup.mv_bound
#print axioms ThermoBlowup.weak_row_pointwise_core
#print axioms ThermoBlowup.clNW_aux
#print axioms ThermoBlowup.weak_row_family
-- ψ_amp(F₀)/f(0) → 1 and Lemma centralspacev4:pinpair for the constructed family
#print axioms ThermoBlowup.amp_psiU_core
#print axioms ThermoBlowup.amp_F0_final
#print axioms ThermoBlowup.amp_F0_family
#print axioms ThermoBlowup.norm_F0_le
#print axioms ThermoBlowup.row_Fa_family
#print axioms ThermoBlowup.pinpair_asym_bound
#print axioms ThermoBlowup.amp_pinpair_family
-- Analytic semigroups of sectorial operators (Dunford integral, semigroup law, generator, Laplace transform, VOC, bounded perturbations)
#print axioms ThermoBlowup.Sectorial.sectorContourInt_homotopy_eq
#print axioms ThermoBlowup.Sectorial.sectorContourInt_exp_div_right
#print axioms ThermoBlowup.Sectorial.sectorContourInt_exp_div_left
#print axioms ThermoBlowup.Sectorial.hasDerivAt_resolvent
#print axioms ThermoBlowup.Sectorial.dunfordOp_eq_of_admissible
#print axioms ThermoBlowup.Sectorial.norm_semigroup_le
#print axioms ThermoBlowup.Sectorial.norm_semigroup_le_shift
#print axioms ThermoBlowup.Sectorial.semigroup_comm_resolvent
#print axioms ThermoBlowup.Sectorial.semigroup_mul
#print axioms ThermoBlowup.Sectorial.semigroup_hasDerivAt
#print axioms ThermoBlowup.Sectorial.semigroup_mem_dom
#print axioms ThermoBlowup.Sectorial.semigroup_apply_T
#print axioms ThermoBlowup.Sectorial.semigroup_comm_T
#print axioms ThermoBlowup.Sectorial.semigroup_hasDerivAt_apply
#print axioms ThermoBlowup.Sectorial.semigroup_tendsto_zero
#print axioms ThermoBlowup.Sectorial.semigroup_continuousOn
#print axioms ThermoBlowup.Sectorial.semigroup_hasDerivWithinAt_apply
#print axioms ThermoBlowup.Sectorial.integrableOn_laplace_semigroup
#print axioms ThermoBlowup.Sectorial.laplace_semigroup
#print axioms ThermoBlowup.Sectorial.exists_analyticSemigroup
#print axioms ThermoBlowup.Sectorial.voc_of_sectorial
#print axioms ThermoBlowup.Sectorial.trick_integral_of_sectorial
#print axioms ThermoBlowup.Sectorial.IsSectorial.add_bounded
#print axioms ThermoBlowup.Sectorial.exists_analyticSemigroup_add_bounded
-- Lemma centralgraphv4:free on the full adjoint domain (Hermite coordinates)
#print axioms ThermoBlowup.x2_sum
#print axioms ThermoBlowup.ax2Op_ae
#print axioms ThermoBlowup.DstarOp_ae
#print axioms ThermoBlowup.DstarOp_adjoint
#print axioms ThermoBlowup.freeOp_eq
#print axioms ThermoBlowup.free_adjoint_coeff
#print axioms ThermoBlowup.free_adjoint_graph
-- Theorem nativesectorv4:green: the cut identification (helper B, Task I)
#print axioms ThermoBlowup.CutIdent.gauge_operator
#print axioms ThermoBlowup.CutIdent.common_gauge
#print axioms ThermoBlowup.CutIdent.integral_xOf_Ioi
#print axioms ThermoBlowup.CutIdent.integrableOn_xOf_Ioi_iff
#print axioms ThermoBlowup.CutIdent.intervalIntegral_xOf
#print axioms ThermoBlowup.CutIdent.kernel_rep
#print axioms ThermoBlowup.CutIdent.weak_of_strong
#print axioms ThermoBlowup.CutIdent.gen_ae
#print axioms ThermoBlowup.CutIdent.scalar_flux
#print axioms ThermoBlowup.CutIdent.flatW_ftc
#print axioms ThermoBlowup.CutIdent.flat_flux
#print axioms ThermoBlowup.CutIdent.cold_ode
#print axioms ThermoBlowup.CutIdent.cold_wronskian
#print axioms ThermoBlowup.CutIdent.cold_robin
#print axioms ThermoBlowup.CutIdent.memLp_dEta
#print axioms ThermoBlowup.CutIdent.memLp_wEta
#print axioms ThermoBlowup.CutIdent.memLp_fEta
#print axioms ThermoBlowup.CutIdent.W_eq_cpot
#print axioms ThermoBlowup.CutIdent.dEta_flux
#print axioms ThermoBlowup.CutIdent.dEta_robin
#print axioms ThermoBlowup.CutIdent.scalar_robin_strong
#print axioms ThermoBlowup.CutIdent.scalar_robin
#print axioms ThermoBlowup.CutIdent.set_identity
#print axioms ThermoBlowup.CutIdent.cut_identification
#print axioms ThermoBlowup.CutIdent.cut_identification_cold
#print axioms ThermoBlowup.CutIdent.scalar_far_on_cut
#print axioms ThermoBlowup.CutIdent.scalar_L1_on_cut
#print axioms ThermoBlowup.CutIdent.scalar_L2_on_cut
-- The Robin-cut decomposition, the bilinear symmetry and the transposition rule (helper B)
#print axioms ThermoBlowup.CutDecomp.flat_prop_cold
#print axioms ThermoBlowup.CutDecomp.conjRep_inv_src
#print axioms ThermoBlowup.CutDecomp.cold_row_identity
#print axioms ThermoBlowup.CutDecomp.native_corner
#print axioms ThermoBlowup.CutDecomp.ell0_le
#print axioms ThermoBlowup.CutDecomp.native_weighted_column
#print axioms ThermoBlowup.CutDecomp.kernel_transpose_cut
#print axioms ThermoBlowup.CutDecomp.cut_decomposition_hot
#print axioms ThermoBlowup.CutDecomp.cut_decomposition_cold
#print axioms ThermoBlowup.CutDecomp.bilin_flux
#print axioms ThermoBlowup.CutDecomp.bilinear_symm
#print axioms ThermoBlowup.CutDecomp.kernel_continuousOn_joint
#print axioms ThermoBlowup.CutDecomp.star_identity
#print axioms ThermoBlowup.CutDecomp.iter_corner
#print axioms ThermoBlowup.CutDecomp.kernel_transpose_sw
#print axioms ThermoBlowup.CutDecomp.kernel_transpose
#print axioms ThermoBlowup.CutDecomp.cold_column_identity
#print axioms ThermoBlowup.CutDecomp.cold_column_physical
-- The native Green identity, the fuel comparison and the burning rows in the sector (helper B)
#print axioms ThermoBlowup.GreenIdent.jump_ibp
#print axioms ThermoBlowup.GreenIdent.weak_of_strong_jump
#print axioms ThermoBlowup.GreenIdent.kernel_rep_gen
#print axioms ThermoBlowup.GreenIdent.native_green_identity
#print axioms ThermoBlowup.GreenIdent.native_green_identity_paper
#print axioms ThermoBlowup.GreenIdent.robin_ibp
#print axioms ThermoBlowup.GreenIdent.weak_of_strong_robin
#print axioms ThermoBlowup.GreenIdent.memLp_kernel_row
#print axioms ThermoBlowup.GreenIdent.native_green_solution
#print axioms ThermoBlowup.GreenIdent.theta_decay
#print axioms ThermoBlowup.GreenIdent.R0_decay
#print axioms ThermoBlowup.GreenIdent.uMinus'_le_exp
#print axioms ThermoBlowup.GreenIdent.theta0_le
#print axioms ThermoBlowup.GreenIdent.idealSol_decay
#print axioms ThermoBlowup.GreenIdent.poly_exp_le
#print axioms ThermoBlowup.GreenIdent.idealSol_memLp_μ₂
#print axioms ThermoBlowup.GreenIdent.idealSolD_memLp
#print axioms ThermoBlowup.GreenIdent.potential_idealSol_memLp
#print axioms ThermoBlowup.GreenIdent.idealSol_green_identity
#print axioms ThermoBlowup.GreenIdent.green_le_frak
#print axioms ThermoBlowup.GreenIdent.native_row_L1
#print axioms ThermoBlowup.GreenIdent.sector_fuel_compare
#print axioms ThermoBlowup.GreenIdent.sector_fuel_solution
#print axioms ThermoBlowup.GreenIdent.S1_le_L2
#print axioms ThermoBlowup.GreenIdent.fEta_facts
#print axioms ThermoBlowup.GreenIdent.native_row_energy
#print axioms ThermoBlowup.GreenIdent.frak_le_green
#print axioms ThermoBlowup.GreenIdent.local_row
#print axioms ThermoBlowup.GreenIdent.norm_le_of_logDeriv
#print axioms ThermoBlowup.GreenIdent.cold_ratio_bound
#print axioms ThermoBlowup.GreenIdent.cold_piece
#print axioms ThermoBlowup.GreenIdent.cold_rows
#print axioms ThermoBlowup.GreenIdent.burning_inner
#print axioms ThermoBlowup.GreenIdent.burning_energy_mass
#print axioms ThermoBlowup.GreenIdent.burning_energy
#print axioms ThermoBlowup.GreenIdent.burning_norm
#print axioms ThermoBlowup.GreenIdent.hot_mass
#print axioms ThermoBlowup.GreenIdent.frame_mid
#print axioms ThermoBlowup.GreenIdent.frame_hot
#print axioms ThermoBlowup.GreenIdent.local_frame
-- The free frame on the sector and burninterv4:feedback (helper B)
#print axioms ThermoBlowup.SectorFrame.sector_den_ge
#print axioms ThermoBlowup.SectorFrame.thermal_inv_hermite
#print axioms ThermoBlowup.SectorFrame.dilOp_hermite_zero
#print axioms ThermoBlowup.SectorFrame.dilOp_hermite_succ
#print axioms ThermoBlowup.SectorFrame.frameOp_hermite_zero
#print axioms ThermoBlowup.SectorFrame.frameOp_hermite_succ
#print axioms ThermoBlowup.SectorFrame.norm_frameOp_le
#print axioms ThermoBlowup.SectorFrame.norm_frameOp_apply_le
#print axioms ThermoBlowup.SectorFrame.CutRows.row_le
#print axioms ThermoBlowup.SectorFrame.CutRows.frame_le
#print axioms ThermoBlowup.SectorFrame.frameOp_mem_ouDomain
#print axioms ThermoBlowup.SectorFrame.CutRows.weighted_frame_le
#print axioms ThermoBlowup.SectorFrame.CutRows.feedback
-- Lemma centralgraphv4:adjoint for the constructed family
#print axioms ThermoBlowup.DirectHyp.Ef2_le
#print axioms ThermoBlowup.row_adjoint_fuel
#print axioms ThermoBlowup.row_adjoint_thermal
#print axioms ThermoBlowup.row_dil_pairing
#print axioms ThermoBlowup.fuel_rhs_ae
#print axioms ThermoBlowup.thermal_rhs_ae
#print axioms ThermoBlowup.norm_burn_le
#print axioms ThermoBlowup.row_adjoint_graph
#print axioms ThermoBlowup.adj_poly
#print axioms ThermoBlowup.DirectHyp.scale_facts
#print axioms ThermoBlowup.weak_adjoint_core
#print axioms ThermoBlowup.amp_adjoint_core
#print axioms ThermoBlowup.weak_adjoint_family
#print axioms ThermoBlowup.amp_adjoint_family
-- Lemma uc8:laplace: sectoriality of the realized operators (helper A, Task J)
#print axioms ThermoBlowup.SemigroupReal.ouDomain_dense
#print axioms ThermoBlowup.SemigroupReal.ouRes_isResolventOn
#print axioms ThermoBlowup.SemigroupReal.ouGenLin_isSectorial
#print axioms ThermoBlowup.SemigroupReal.ouGenLin_isSectorial_nonEig
#print axioms ThermoBlowup.SemigroupReal.freeRes_isResolventOn
#print axioms ThermoBlowup.SemigroupReal.freeOpLin_isSectorial
#print axioms ThermoBlowup.SemigroupReal.commonLin_isSectorial
#print axioms ThermoBlowup.SemigroupReal.commonLin_isSectorial_nonEig
#print axioms ThermoBlowup.SemigroupReal.isSectorial_prod
#print axioms ThermoBlowup.SemigroupReal.isSectorial_shift_vertex
#print axioms ThermoBlowup.SemigroupReal.isSectorial_on_nonEig
#print axioms ThermoBlowup.SemigroupReal.zeroLin_isSectorial
#print axioms ThermoBlowup.SemigroupReal.freeDiag_isSectorial
#print axioms ThermoBlowup.SemigroupReal.coupledLin_isSectorial_explicit
#print axioms ThermoBlowup.SemigroupReal.coupledLin_isSectorial_of_resolvent
#print axioms ThermoBlowup.SemigroupReal.coupledLin_isSectorial
#print axioms ThermoBlowup.SemigroupReal.coupledLin_exists_analyticSemigroup
-- Lemma uc8:laplace: spectral subspaces and the semigroup interfaces (helper A, Task J)
#print axioms ThermoBlowup.SemigroupReal.semigroup_comm_rieszP
#print axioms ThermoBlowup.SemigroupReal.reducedRes_eq_on_U
#print axioms ThermoBlowup.SemigroupReal.reducedResSub_isResolventOn
#print axioms ThermoBlowup.SemigroupReal.sectorial_subspace
#print axioms ThermoBlowup.SemigroupReal.semigroup_subspace_eq
#print axioms ThermoBlowup.SemigroupReal.norm_semigroup_comp_one_sub_rieszP_le
#print axioms ThermoBlowup.SemigroupReal.integrableOn_laplace_subspace
#print axioms ThermoBlowup.SemigroupReal.laplace_subspace_complex
#print axioms ThermoBlowup.SemigroupReal.laplace_subspace_complex_on_U
#print axioms ThermoBlowup.SemigroupReal.laplace_subspace_real
#print axioms ThermoBlowup.SemigroupReal.coupledLin_spectral_subspace
#print axioms ThermoBlowup.SemigroupReal.semigroup_eigen_of_sectorial
#print axioms ThermoBlowup.SemigroupReal.voc_stable_of_sectorial
#print axioms ThermoBlowup.SemigroupReal.voc_stable_of_riesz
#print axioms ThermoBlowup.SemigroupReal.representation_full_of_sectorial
#print axioms ThermoBlowup.SemigroupReal.trick_semigroup_of_riesz
#print axioms ThermoBlowup.SemigroupReal.causal_A8_of_riesz
#print axioms ThermoBlowup.SemigroupReal.artificialLin_isSectorial
#print axioms ThermoBlowup.SemigroupReal.frozenBComplex_isSectorial
#print axioms ThermoBlowup.SemigroupReal.frozenBComplex_exists_analyticSemigroup
#print axioms ThermoBlowup.SemigroupReal.coupledLin_voc_stable
#print axioms ThermoBlowup.SemigroupReal.coupledLin_representation_full
#print axioms ThermoBlowup.SemigroupReal.coupledLin_trick_semigroup
#print axioms ThermoBlowup.SemigroupReal.coupledLin_augmented_exists_analyticSemigroup
-- Proposition fimiv7:representation and Lemma uc8:trick for the realized augmented operator
#print axioms ThermoBlowup.SemigroupReal.isSectorial_nonEig_of_compact
#print axioms ThermoBlowup.SemigroupReal.augmented_isSectorial_nonEig
#print axioms ThermoBlowup.SemigroupReal.augmented_representation
#print axioms ThermoBlowup.SemigroupReal.augmented_stable_laplace
-- Lemma uc8:hY for the constructed family
#print axioms ThermoBlowup.profile_H6_dot
#print axioms ThermoBlowup.aestronglyMeasurable_deriv_param
#print axioms ThermoBlowup.profile_continuousOn
#print axioms ThermoBlowup.dot_aestronglyMeasurable
#print axioms ThermoBlowup.hY_cold_point
#print axioms ThermoBlowup.hY_strip_point
#print axioms ThermoBlowup.hY_hot_point
#print axioms ThermoBlowup.sqrt_add3_le
#print axioms ThermoBlowup.hY_L2
#print axioms ThermoBlowup.Pstar_le_mul
#print axioms ThermoBlowup.cold_coeff_small
#print axioms ThermoBlowup.hot_near_small
#print axioms ThermoBlowup.hot_far_small
#print axioms ThermoBlowup.hY_cold_region
#print axioms ThermoBlowup.hY_strip_region
#print axioms ThermoBlowup.hY_hot_region
#print axioms ThermoBlowup.hY_large
#print axioms ThermoBlowup.hY_regions_family
#print axioms ThermoBlowup.setIntegral_Icc_le_const
#print axioms ThermoBlowup.hY_family
-- Lemma geompairv4:variation for the constructed family
#print axioms ThermoBlowup.gw_le_gw_one_mul
#print axioms ThermoBlowup.tail_poly_gw_le
#print axioms ThermoBlowup.cold_ratio_le
#print axioms ThermoBlowup.natural_gauss_le
#print axioms ThermoBlowup.gauss_flux_on
#print axioms ThermoBlowup.cold_fluxes
#print axioms ThermoBlowup.cold_sum_arith
#print axioms ThermoBlowup.cold_integrands
#print axioms ThermoBlowup.hot_Ef_le
#print axioms ThermoBlowup.hot_poly_arith
#print axioms ThermoBlowup.hot_integrands
#print axioms ThermoBlowup.strip_cs
#print axioms ThermoBlowup.exp_three_le
#print axioms ThermoBlowup.strip_facts
#print axioms ThermoBlowup.f_ratio_le
#print axioms ThermoBlowup.variation_of_hyp
#print axioms ThermoBlowup.variation_large
#print axioms ThermoBlowup.variation_family
-- Lemma mixedsourcev4:gaussian, vector form with polynomial scale relations
#print axioms ThermoBlowup.exp_le_scale_poly
#print axioms ThermoBlowup.gaussian_transfer_tail_poly
#print axioms ThermoBlowup.gaussian_transfer_poly
#print axioms ThermoBlowup.sq_le_sum_sq_left
#print axioms ThermoBlowup.sq_le_sum_sq_right
#print axioms ThermoBlowup.components_of_vec
#print axioms ThermoBlowup.abs_le_vec_norm
#print axioms ThermoBlowup.gaussian_transfer_vec
#print axioms ThermoBlowup.gaussian_transfer_tail_vec
#print axioms ThermoBlowup.DirectHyp.scale_poly
#print axioms ThermoBlowup.Pstar_le_poly
-- Lemma ct17:transfer for the constructed family
#print axioms ThermoBlowup.gauss_transfer_lin
#print axioms ThermoBlowup.ct17_profile
#print axioms ThermoBlowup.ct17_pair
#print axioms ThermoBlowup.ct17_gauss_family
#print axioms ThermoBlowup.sqrt_mul_rpow_neg_half
#print axioms ThermoBlowup.ct17_prepared_family
#print axioms ThermoBlowup.ct17_burning_family
#print axioms ThermoBlowup.ct17_obs_family
#print axioms ThermoBlowup.ct17_obs_norm_family
-- Corollary outv4:scale: c_out at z = a^{3/2} and the complex transition limits
#print axioms ThermoBlowup.outer_numerator_explicit
#print axioms ThermoBlowup.rootQ_real
#print axioms ThermoBlowup.root_three_halves_bounds
#print axioms ThermoBlowup.Delta_three_halves
#print axioms ThermoBlowup.mul_exp_neg_div48_le_inv
#print axioms ThermoBlowup.numerator_error_three_halves
#print axioms ThermoBlowup.cout_three_halves
#print axioms ThermoBlowup.cout_three_halves_exists
#print axioms ThermoBlowup.sqrtC_sq
#print axioms ThermoBlowup.sqrtC_re_pos
#print axioms ThermoBlowup.rootQ_scaling
#print axioms ThermoBlowup.ctr_scaling_complex
#print axioms ThermoBlowup.ctrC_small
#print axioms ThermoBlowup.ctrC_large
-- Theorem ampadjv4:theorem for the actual amplitude row, pointwise form
#print axioms ThermoBlowup.FinHyp.pointwise_sizes
#print axioms ThermoBlowup.actual_ampadj_pointwise
#print axioms ThermoBlowup.actual_decomp_pointwise
#print axioms ThermoBlowup.finR_eq
#print axioms ThermoBlowup.amp_sizes_conv
#print axioms ThermoBlowup.finW_ge_one
#print axioms ThermoBlowup.amp_pointwise_family
#print axioms ThermoBlowup.amp_pointwise_family_exists
-- Lemma uc8:pairings: pairing tools, (uc8:pairD), profile and burning pairings
#print axioms ThermoBlowup.ouRep_im_zero
#print axioms ThermoBlowup.norm_ouRep_eq
#print axioms ThermoBlowup.inner_real_le
#print axioms ThermoBlowup.P_big_of_hyp
#print axioms ThermoBlowup.gw_div_hRat
#print axioms ThermoBlowup.cut_weights
#print axioms ThermoBlowup.ext_moment
#print axioms ThermoBlowup.piecewise_integral
#print axioms ThermoBlowup.amp_cold_u_pt
#print axioms ThermoBlowup.amp_hot_u_pt
#print axioms ThermoBlowup.amp_cold_v_pt
#print axioms ThermoBlowup.amp_hot_v_pt
#print axioms ThermoBlowup.amp_T9_arith
#print axioms ThermoBlowup.amp_T9_gen
#print axioms ThermoBlowup.amp_T9_core
#print axioms ThermoBlowup.gw_mul_ratio
#print axioms ThermoBlowup.weak_cold_u_pt
#print axioms ThermoBlowup.weak_ext_pt
#print axioms ThermoBlowup.weak_T9_arith
#print axioms ThermoBlowup.weak_T9_gen
#print axioms ThermoBlowup.weak_T9_core
#print axioms ThermoBlowup.inner_le_dom
#print axioms ThermoBlowup.gw_ratio_eq_inv_hRat
#print axioms ThermoBlowup.gw_sq_div
#print axioms ThermoBlowup.inv_gw_le
#print axioms ThermoBlowup.amp_profile_gen
#print axioms ThermoBlowup.burn_pair_le
#print axioms ThermoBlowup.sqrt_le_poly
#print axioms ThermoBlowup.poly_mono
#print axioms ThermoBlowup.uc8_pairD_family
-- Lemma uc8:weakrow at every true scale; the maximum scale of DirectHyp
#print axioms ThermoBlowup.weak_row_family_hyp
#print axioms ThermoBlowup.directHyp_family_max
#print axioms ThermoBlowup.asmP_max_eq
-- The profile fields F0 - Sdot and Fa-dot of the constructed family
#print axioms ThermoBlowup.memLp_of_sq_integrableOn
#print axioms ThermoBlowup.norm_toLp_real
#print axioms ThermoBlowup.Pstar_le_P
#print axioms ThermoBlowup.profile_fields_family
-- Lemma uc8:pairings for the constructed family
#print axioms ThermoBlowup.prof_bound_arith
#print axioms ThermoBlowup.lift_bound
#print axioms ThermoBlowup.rj_arith
#print axioms ThermoBlowup.rv_arith
#print axioms ThermoBlowup.re_arith
#print axioms ThermoBlowup.uc8_pairings_family
-- Proposition reactbridgev5:obstruction for the constructed family
#print axioms ThermoBlowup.mu_lt_a
#print axioms ThermoBlowup.family_hot_asymptotics
#print axioms ThermoBlowup.family_pair
#print axioms ThermoBlowup.obstruction_family
-- Lemma coldtrajv5:raw for the constructed family
#print axioms ThermoBlowup.evenExt_hasDerivAt
#print axioms ThermoBlowup.oddExt_hasDerivAt
#print axioms ThermoBlowup.steady_even
#print axioms ThermoBlowup.classical_point_facts
#print axioms ThermoBlowup.coldtraj_raw_point
#print axioms ThermoBlowup.coldtraj_raw_family
-- Theorem fimiv7:burningdensity under (N1)-(N5)
#print axioms ThermoBlowup.QBf_diff_le
#print axioms ThermoBlowup.QBf_diff_hot
#print axioms ThermoBlowup.burn_taylor
#print axioms ThermoBlowup.burn_hot_pt
#print axioms ThermoBlowup.cs_bracket
#print axioms ThermoBlowup.cs_prefactor
#print axioms ThermoBlowup.BurnInputs.cold_u
#print axioms ThermoBlowup.BurnInputs.pt_u
#print axioms ThermoBlowup.BurnInputs.pt_Eu
#print axioms ThermoBlowup.BurnInputs.pt_h
#print axioms ThermoBlowup.BurnInputs.pt_env
#print axioms ThermoBlowup.burning_density
-- Lemma hottempv5:forcing for the constructed family
#print axioms ThermoBlowup.anchor_scale
#print axioms ThermoBlowup.hot_forcing_explicit
#print axioms ThermoBlowup.hot_forcing_family
-- Theorem hotstripv5:comparison
#print axioms ThermoBlowup.stripW_t
#print axioms ThermoBlowup.stripW_x
#print axioms ThermoBlowup.stripW_xx
#print axioms ThermoBlowup.stripW_super
#print axioms ThermoBlowup.strip_adverse
#print axioms ThermoBlowup.hot_strip_comparison
-- Corollary hotstripv5:smalltrace
#print axioms ThermoBlowup.interior_distances
#print axioms ThermoBlowup.waiting_condition
#print axioms ThermoBlowup.wait_persists
#print axioms ThermoBlowup.hot_strip_smalltrace
-- Lemma rc9:riccati for the constructed family
#print axioms ThermoBlowup.rc_riccati
#print axioms ThermoBlowup.rc_small
#print axioms ThermoBlowup.rc_b0k
#print axioms ThermoBlowup.ric_abstract
#print axioms ThermoBlowup.ric_family
#print axioms ThermoBlowup.exists_eta0
#print axioms ThermoBlowup.riccati_family
#print axioms ThermoBlowup.riccati_family_c
-- Proposition rc9:rel for the constructed family
#print axioms ThermoBlowup.rc_w_derivs
#print axioms ThermoBlowup.rc_weq_alg
#print axioms ThermoBlowup.rel_of_ricfacts
#print axioms ThermoBlowup.relative_fuel_family
-- Corollaries hotfuelv5:initial and hotfuelgradv5:initial for the constructed family
#print axioms ThermoBlowup.hfi_abstract
#print axioms ThermoBlowup.hot_fuel_initial_family
#print axioms ThermoBlowup.hot_fuel_initial_gradient_family
-- Proposition hottempgradv5:initialdata for the constructed family
#print axioms ThermoBlowup.cutoff_deriv_zero
#print axioms ThermoBlowup.baseV0_hasDerivAt
#print axioms ThermoBlowup.hot_temp_initial_gradient_family
-- HeatGradient: initial-derivative variants of the local heat estimate
#print axioms ThermoBlowup.heatSG_lip_of_lip
#print axioms ThermoBlowup.heat_duhamel_lipschitz_I
#print axioms ThermoBlowup.heat_gradient_center_I
#print axioms ThermoBlowup.heat_strip_gradient_I
#print axioms ThermoBlowup.drift_strip_gradient_I
#print axioms ThermoBlowup.drift_local_gradient_trunc
-- HotTempGradient: Theorem hottempgradv5:theorem and Lemma hottempgradv5:forcing as stated
#print axioms ThermoBlowup.region_local_gradient
#print axioms ThermoBlowup.abs_sub_le_of_deriv_le
#print axioms ThermoBlowup.le_exp_mul_of_log_sub_le
#print axioms ThermoBlowup.exp_quarter_le_four_thirds
#print axioms ThermoBlowup.SlowChart.compare
#print axioms ThermoBlowup.hasDerivAt_stripCut
#print axioms ThermoBlowup.SlowChart.cut_motion
#print axioms ThermoBlowup.rpow_five_halves_eq
#print axioms ThermoBlowup.near_collar_arith
#print axioms ThermoBlowup.far_region_arith
#print axioms ThermoBlowup.hot_temp_gradient
#print axioms ThermoBlowup.dilation_gaussian_bound
#print axioms ThermoBlowup.hot_temp_gradient_full
#print axioms ThermoBlowup.hot_g_bounds
#print axioms ThermoBlowup.hot_forcing_raw
#print axioms ThermoBlowup.hot_temp_gradient_raw
-- HotTempCutoff: Corollary hottempgradv5:cutoff as stated
#print axioms ThermoBlowup.cutDil_inner
#print axioms ThermoBlowup.cutDil_outer
#print axioms ThermoBlowup.cutoff_dilation_fixed
#print axioms ThermoBlowup.cutoff_remote_tail
#print axioms ThermoBlowup.cutoff_prepared
#print axioms ThermoBlowup.measurable_cutDil
#print axioms ThermoBlowup.hot_temp_cutoff
-- HotBarrier: the hot fuel barrier as a function and Theorem hotfuelv5:theorem as stated
#print axioms ThermoBlowup.hotBar_eq
#print axioms ThermoBlowup.hotBar_pos
#print axioms ThermoBlowup.hbH_hasDerivAt_x
#print axioms ThermoBlowup.hbL_hasDerivAt_x
#print axioms ThermoBlowup.hotBar_hasDerivAt_x
#print axioms ThermoBlowup.hotBar_hasDerivAt_xx
#print axioms ThermoBlowup.hotBar_hasDerivAt_t
#print axioms ThermoBlowup.hb_material
#print axioms ThermoBlowup.hb_bracket
#print axioms ThermoBlowup.hotBar_outer
#print axioms ThermoBlowup.hb_Lxx2_bound
#print axioms ThermoBlowup.hot_fuel_comparison
-- HotFuelGradient: the local gradient estimate with diffusion ν, the barrier log-variation and the backward window
#print axioms ThermoBlowup.deriv_comp_mul_left_real
#print axioms ThermoBlowup.region_local_gradient_nu
#print axioms ThermoBlowup.hb_logx_bound
#print axioms ThermoBlowup.hbL_hasDerivAt_t
#print axioms ThermoBlowup.hbL_t_bound
#print axioms ThermoBlowup.hbH_range
#print axioms ThermoBlowup.hbL_eq_QBf
#print axioms ThermoBlowup.abs_log_sub_le_one_of_two
#print axioms ThermoBlowup.log_fuelPi
#print axioms ThermoBlowup.SlowChart.xi_log
#print axioms ThermoBlowup.fuel_window
-- HotFuelCylinders: Lemma hotfuelgradv5:cylinders as stated
#print axioms ThermoBlowup.fuel_compare
#print axioms ThermoBlowup.hot_fuel_cylinders
-- HotFuelTheorem: Theorem hotfuelgradv5:theorem and Corollary hotfuelgradv5:gaussian as stated
#print axioms ThermoBlowup.rpow_nat_add_half
#print axioms ThermoBlowup.exp_half_log_sub
#print axioms ThermoBlowup.fuelBar_eq
#print axioms ThermoBlowup.hot_fuel_gradient
#print axioms ThermoBlowup.hot_fuel_gaussian
-- KernelIdent (helper A, Task K): Fourier uniqueness, causal kernels, kernel identification, Laplace formula
#print axioms ThermoBlowup.KernelIdent.fourier_unique_continuousAt
#print axioms ThermoBlowup.KernelIdent.fourier_unique_ae
#print axioms ThermoBlowup.KernelIdent.fourier_eq_ae
#print axioms ThermoBlowup.KernelIdent.fourier_eq_of_continuousAt
#print axioms ThermoBlowup.KernelIdent.weighted_norm_le_of_ae_eq_of_continuousAt
#print axioms ThermoBlowup.KernelIdent.continuousAt_causalKernelOp
#print axioms ThermoBlowup.KernelIdent.continuousAt_causalKernel
#print axioms ThermoBlowup.KernelIdent.integrable_exp_mul_causalKernelOp
#print axioms ThermoBlowup.KernelIdent.integrable_causalKernelOp
#print axioms ThermoBlowup.KernelIdent.integrable_exp_mul_causalKernel
#print axioms ThermoBlowup.KernelIdent.integrable_causalKernel
#print axioms ThermoBlowup.KernelIdent.fourier_causalKernel
#print axioms ThermoBlowup.KernelIdent.fourier_causalKernel_on_U
#print axioms ThermoBlowup.KernelIdent.fourier_causalKernelOp
#print axioms ThermoBlowup.KernelIdent.fourier_causalKernelOp_on_U
#print axioms ThermoBlowup.KernelIdent.continuousAt_antiCausalKernel
#print axioms ThermoBlowup.KernelIdent.integrable_exp_mul_antiCausalKernel
#print axioms ThermoBlowup.KernelIdent.integrable_antiCausalKernel
#print axioms ThermoBlowup.KernelIdent.fourier_antiCausalKernel
#print axioms ThermoBlowup.KernelIdent.resolvent_comp_of_eigen
#print axioms ThermoBlowup.KernelIdent.resolvent_comp_of_rank_one_riesz
#print axioms ThermoBlowup.KernelIdent.continuousAt_semigroupKernelOp
#print axioms ThermoBlowup.KernelIdent.continuousAt_semigroupKernel
#print axioms ThermoBlowup.KernelIdent.integrable_semigroupKernelOp
#print axioms ThermoBlowup.KernelIdent.integrable_semigroupKernel
#print axioms ThermoBlowup.KernelIdent.fourier_semigroupKernelOp
#print axioms ThermoBlowup.KernelIdent.fourier_semigroupKernel
#print axioms ThermoBlowup.KernelIdent.stable_kernel_ident
#print axioms ThermoBlowup.KernelIdent.stable_kernel_ident_op
#print axioms ThermoBlowup.KernelIdent.kernel_ident
#print axioms ThermoBlowup.KernelIdent.kernel_ident_op
#print axioms ThermoBlowup.KernelIdent.kernel_ident_of_eigen
#print axioms ThermoBlowup.KernelIdent.kernel_ident_op_of_eigen
#print axioms ThermoBlowup.KernelIdent.laplace_formula_of_riesz
#print axioms ThermoBlowup.KernelIdent.laplace_formula_op_of_riesz
#print axioms ThermoBlowup.KernelIdent.fourier_causalExpKernel
-- KernelIdent2 (helper A, Task K): the realized operators and the dyadic kernel
#print axioms ThermoBlowup.KernelIdent.augmented_kernel_ident_op_of_resolvent
#print axioms ThermoBlowup.KernelIdent.augmented_kernel_ident
#print axioms ThermoBlowup.KernelIdent.coupledLin_stable_kernel_ident
#print axioms ThermoBlowup.KernelIdent.coupledLin_stable_kernel_ident_op
#print axioms ThermoBlowup.KernelIdent.coupledLin_kernel_ident
#print axioms ThermoBlowup.KernelIdent.coupledLin_kernel_ident_op
#print axioms ThermoBlowup.KernelIdent.coupledLin_laplace_formula_op
#print axioms ThermoBlowup.KernelIdent.coupledLin_kernel_ident_exists
#print axioms ThermoBlowup.KernelIdent.continuousAt_Kline
#print axioms ThermoBlowup.KernelIdent.continuousAt_dyadicKernel
#print axioms ThermoBlowup.KernelIdent.mkLineHyp_of_band
#print axioms ThermoBlowup.KernelIdent.dyadicKernel_spec
#print axioms ThermoBlowup.KernelIdent.transfer_band_bounds
#print axioms ThermoBlowup.KernelIdent.band_inversion_ident_semigroup_op
#print axioms ThermoBlowup.KernelIdent.dyadic_inversion_ident_semigroup_op
#print axioms ThermoBlowup.KernelIdent.dyadic_inversion_ident_semigroup
#print axioms ThermoBlowup.KernelIdent.band_inversion_ident_stable_op
-- HotFlatTheorem: the flattening ℓ and Theorem hotflatv5:theorem as stated
#print axioms ThermoBlowup.flatEll_of_le
#print axioms ThermoBlowup.flatEll_of_ge
#print axioms ThermoBlowup.flatEll_hasDerivAt
#print axioms ThermoBlowup.flatEll_deriv
#print axioms ThermoBlowup.flatEll_monotone
#print axioms ThermoBlowup.flatEll_range
#print axioms ThermoBlowup.smoothTransition_deriv_bound
#print axioms ThermoBlowup.smoothStep_hasDerivAt
#print axioms ThermoBlowup.flatEll_second
#print axioms ThermoBlowup.flatEll_contDiff
#print axioms ThermoBlowup.abs_log_annulus
#print axioms ThermoBlowup.flat_time_part
#print axioms ThermoBlowup.flat_space_part
#print axioms ThermoBlowup.hot_flat_theorem
-- SectorRed (helper B, Task P): nativesectorv4:green for the actual profile; inputs of sectorcoupledv4:reduction
#print axioms ThermoBlowup.SectorRed.scale_facts
#print axioms ThermoBlowup.SectorRed.window_facts
#print axioms ThermoBlowup.SectorRed.epsE_le_one
#print axioms ThermoBlowup.SectorRed.q_lower
#print axioms ThermoBlowup.SectorRed.hot_lower
#print axioms ThermoBlowup.SectorRed.scalarAct
#print axioms ThermoBlowup.SectorRed.nativeAct
#print axioms ThermoBlowup.SectorRed.cold_data
#print axioms ThermoBlowup.SectorRed.act_cut
#print axioms ThermoBlowup.SectorRed.actualGreen_nativeAct
#print axioms ThermoBlowup.SectorRed.actual_green
#print axioms ThermoBlowup.SectorRed.exists_cutRows
#print axioms ThermoBlowup.SectorRed.family_green
#print axioms ThermoBlowup.SectorRed.sector_even_ne_zero
#print axioms ThermoBlowup.SectorRed.sector_chatC_lipschitz
#print axioms ThermoBlowup.SectorRed.sector_rank_inputs
#print axioms ThermoBlowup.SectorRed.point_L1
#print axioms ThermoBlowup.SectorRed.therm_deriv_sup
#print axioms ThermoBlowup.SectorRed.rows_col_L1
#print axioms ThermoBlowup.SectorRed.bracket_le
#print axioms ThermoBlowup.SectorRed.rows_hot_term_le
#print axioms ThermoBlowup.SectorRed.sector_fuel_compare_abs
#print axioms ThermoBlowup.SectorRed.sector_fuel_solution_abs
#print axioms ThermoBlowup.SectorRed.actual_q_close
#print axioms ThermoBlowup.SectorRed.actual_fuel_compare
#print axioms ThermoBlowup.SectorRed.actual_fuel_weighted
#print axioms ThermoBlowup.SectorRed.serSol_evenSol
#print axioms ThermoBlowup.SectorRed.actual_cold_free
#print axioms ThermoBlowup.SectorRed.actual_chat_close
-- AuditCompletions: directv4:tail-growth and uc8:strip as stated
#print axioms ThermoBlowup.tail_rpow_facts
#print axioms ThermoBlowup.tail_growth_stated
#print axioms ThermoBlowup.strip_deriv_bound_vec
-- HotFlatComparison: hotflatv5:comparison
#print axioms ThermoBlowup.chart_time_deriv
#print axioms ThermoBlowup.chart_temperature_comparison
#print axioms ThermoBlowup.hot_flat_comparison
#print axioms ThermoBlowup.hot_flat_comparison_chart
-- FuelCommonStated: fuelcommonv4:resolvent as stated for the constructed profiles
#print axioms ThermoBlowup.fuelcommonv4_family_stated
-- RankOneParticular: outv4:rankone, the in-particular assertion
#print axioms ThermoBlowup.cOut_lower_outv4
#print axioms ThermoBlowup.cOut_inv_le_outv4
#print axioms ThermoBlowup.rank_one_unit
#print axioms ThermoBlowup.outv4_rankone_particular
-- RelParticular: extcutv4:relative as stated for the constructed family
#print axioms ThermoBlowup.sqrt_prod_ratio_le
#print axioms ThermoBlowup.hasDerivAt_innerQ
#print axioms ThermoBlowup.extcutv4_relative_stated
-- MomentsStated: momv4:theorem as stated for the constructed family
#print axioms ThermoBlowup.asmP_eq_of_maxima
#print axioms ThermoBlowup.momv4_theorem_family
-- MatchParameterC1: matchv3:parameter-C1 as stated (local C1 branch)
#print axioms ThermoBlowup.MatchHyp.parameter_C1_stated
-- DirectActualFamily: directv4:actual as stated for the constructed family
#print axioms ThermoBlowup.directv4_actual_family
-- CPProfileStated: centralprojv4:profile, the in-particular assertions for the constructed family
#print axioms ThermoBlowup.integral_gw_Ioi
#print axioms ThermoBlowup.sq_integral_bounds
#print axioms ThermoBlowup.div_sqrt_le_of_ge
#print axioms ThermoBlowup.centralprojv4_profile_particular
-- FuelTheoremStated: fuelv4:theorem as stated for the constructed family
#print axioms ThermoBlowup.fuelv4_profile_stated
#print axioms ThermoBlowup.fuelv4_theorem_family
-- AmpAdjStated: the actual amplitude-adjoint decomposition with explicit coefficient
#print axioms ThermoBlowup.lp_decomp_explicit
#print axioms ThermoBlowup.actual_decomp_explicit
#print axioms ThermoBlowup.ampAdjDecomp_explicit
-- AmpAdjStated2: ampadjv4 norm part with c = psi_u(0) and ampoverlapv4:positive
#print axioms ThermoBlowup.ampadj_overlap_core
-- AmpAdjFinal: ampadjv4:theorem as stated for the constructed family
#print axioms ThermoBlowup.one_le_120_mul_gw
#print axioms ThermoBlowup.abs_le_of_gw_mul_le_cut
#print axioms ThermoBlowup.cold_L2_le_of_gw
#print axioms ThermoBlowup.sqrt_le_11_mul
#print axioms ThermoBlowup.gw_div_eq_inv_hRat
#print axioms ThermoBlowup.ouRep_eq_re_of_star
#print axioms ThermoBlowup.ampJ_u_ae
#print axioms ThermoBlowup.ampJ_v_ae
#print axioms ThermoBlowup.amp_sup02_bound
#print axioms ThermoBlowup.amp_sup02_v
#print axioms ThermoBlowup.arith_ampJ
#print axioms ThermoBlowup.arith_amp_sup_u
#print axioms ThermoBlowup.arith_amp_sup_v
#print axioms ThermoBlowup.arith_amp_scale
#print axioms ThermoBlowup.arith_amp_scale1
#print axioms ThermoBlowup.arith_amp_L2
#print axioms ThermoBlowup.ampJ_norm_conv
#print axioms ThermoBlowup.poly_le_poly
#print axioms ThermoBlowup.ampadjv4_theorem_family
-- PoincareX: fuelcommonv4:poincare as stated in X
#print axioms ThermoBlowup.constrained_poincare_quad
#print axioms ThermoBlowup.integral_ouW_Ioi
#print axioms ThermoBlowup.hermiteBasis_zero_ae
#print axioms ThermoBlowup.inner_hermiteBasis_zero
#print axioms ThermoBlowup.norm_sq_eq_integral_ouW
#print axioms ThermoBlowup.repr_sub_smul_zero
#print axioms ThermoBlowup.fuelcommonv4_poincare_X
-- AmpFamilyStated: ampv4:family as stated for the constructed family
#print axioms ThermoBlowup.core_exp_le_c
#print axioms ThermoBlowup.core_fprime_le_c
#print axioms ThermoBlowup.core_dfprime_le_c
#print axioms ThermoBlowup.core_small_c
#print axioms ThermoBlowup.core_dfprime_family_c
#print axioms ThermoBlowup.ampv4_G_core_c
#print axioms ThermoBlowup.ampv4_core_general
#print axioms ThermoBlowup.ampv4_family_stated
-- MixedThermalStated: mixedreactv4:thermal as stated for the constructed family
#print axioms ThermoBlowup.thermalV_pos
#print axioms ThermoBlowup.depth_pos
#print axioms ThermoBlowup.depth_log_deriv
#print axioms ThermoBlowup.Pstar_log_deriv
#print axioms ThermoBlowup.mixedreactv4_thermal_stated
-- HotFuelProfileStated: hotfuelv5:profile as stated for the constructed family
#print axioms ThermoBlowup.log_le_half_self
#print axioms ThermoBlowup.log_le_sqrt_self
#print axioms ThermoBlowup.P_ratio_bounds
#print axioms ThermoBlowup.log_P_window
#print axioms ThermoBlowup.hasDerivAt_QBf_comp
#print axioms ThermoBlowup.mu_div_a_le
#print axioms ThermoBlowup.cut_le_stripCut
#print axioms ThermoBlowup.stripCut_bounds
#print axioms ThermoBlowup.hotXe_gt_two
#print axioms ThermoBlowup.chartB_ge
#print axioms ThermoBlowup.sqrt_threshold
#print axioms ThermoBlowup.yh_window
#print axioms ThermoBlowup.hot_chart_range
#print axioms ThermoBlowup.hotfuelv5_profile_stated
-- HotFuelReactionStated: hotfuelv5:reaction as stated
#print axioms ThermoBlowup.lawRem_eq_QBf
#print axioms ThermoBlowup.crossing_factor_le
#print axioms ThermoBlowup.hotfuelv5_reaction_stated
-- HotMaterialStated: hotfuelv5:material as stated
#print axioms ThermoBlowup.hotfuelv5_material_stated
-- HotStripRefInitStated: hotstripv5:referenceinitial as stated
#print axioms ThermoBlowup.hotstripv5_referenceinitial_explicit
#print axioms ThermoBlowup.hotstripv5_referenceinitial_stated
-- EigenRowFamily: every Hyp-E row of the family, its data, adjoint system and growth
#print axioms ThermoBlowup.eigenRowData_of_hypE
#print axioms ThermoBlowup.eigenRow_tail
#print axioms ThermoBlowup.rowODE_of_eigen
#print axioms ThermoBlowup.rowGrowth_of_eigen
-- DirectRowsAbstract: flux identities, far slope, hot bounds for every K
#print axioms ThermoBlowup.RowODE.flux_all
#print axioms ThermoBlowup.RowODE.slope_far
#print axioms ThermoBlowup.actual_hot12_K
-- DirectRowsFamily: directv4:lem:flux for every Hyp-E row
#print axioms ThermoBlowup.directHyp_family_scale
#print axioms ThermoBlowup.hypE_setup
#print axioms ThermoBlowup.RowODE.psi_deriv
#print axioms ThermoBlowup.directv4_flux_family
-- DirectRowsHot: directv4:lem:fuelhot, psiv-hot, hot for every Hyp-E row
#print axioms ThermoBlowup.hot_side_conditions
#print axioms ThermoBlowup.hypE_hot_setup
#print axioms ThermoBlowup.directv4_fuelhot_family
#print axioms ThermoBlowup.directv4_psivhot_family
#print axioms ThermoBlowup.directv4_hot_family
-- DirectRowsHot: directv4:lem:Xlow for every Hyp-E row
#print axioms ThermoBlowup.true_scale_unique
#print axioms ThermoBlowup.xlow_cut
#print axioms ThermoBlowup.directv4_xlow_family
-- LocalHeatStated: hottempgradv5:localheat as stated
#print axioms ThermoBlowup.localheat_interior
#print axioms ThermoBlowup.localheat_truncated
#print axioms ThermoBlowup.localheat_unit
#print axioms ThermoBlowup.UnitStrip.toDriftStrip
-- LocalHeatStated: hotfuelgradv5:local as stated
#print axioms ThermoBlowup.hotfuelgradv5_local_stated
-- DepthObsKernelStated: depthobsv4:kernel as stated
#print axioms ThermoBlowup.mulOp_norm_le
#print axioms ThermoBlowup.mulOp_comp_norm_le
#print axioms ThermoBlowup.kernel_transfer_op
#print axioms ThermoBlowup.depthobsv4_kernel_stated
-- ChartStated: fimiv7:chart as stated (thresholds, speed bounds, first exit, global existence, clock)
#print axioms ThermoBlowup.polylog_le_rpow
#print axioms ThermoBlowup.rpow_mul_exp_neg_le_one
#print axioms ThermoBlowup.chartB_bounds
#print axioms ThermoBlowup.chart_threshold
#print axioms ThermoBlowup.chart_speed_rel
#print axioms ThermoBlowup.chart_point
#print axioms ThermoBlowup.le_of_continuousOn_Ico
#print axioms ThermoBlowup.chart_good_interval
#print axioms ThermoBlowup.chart_first_exit
#print axioms ThermoBlowup.hasDerivWithinAt_prod_fst
#print axioms ThermoBlowup.hasDerivWithinAt_prod_snd
#print axioms ThermoBlowup.hasDerivAt_prod_fst
#print axioms ThermoBlowup.hasDerivAt_prod_snd
#print axioms ThermoBlowup.IsSolIcc.hasDerivWithinAt_Ici_start
#print axioms ThermoBlowup.lipschitzOnWith_smul_of_norm_le
#print axioms ThermoBlowup.chartE_eq_mul
#print axioms ThermoBlowup.isOpen_chartRegion
#print axioms ThermoBlowup.chartField_contDiffAt
#print axioms ThermoBlowup.chart_den_pos
#print axioms ThermoBlowup.chartField_locallyLipschitz
#print axioms ThermoBlowup.chartSol_bounds
#print axioms ThermoBlowup.chart_rpow_growth
#print axioms ThermoBlowup.chart_global_sigma
#print axioms ThermoBlowup.pow_four_mul_exp_neg_le
#print axioms ThermoBlowup.chart_clock_le
#print axioms ThermoBlowup.chart_global
#print axioms ThermoBlowup.ChartThr.mono
#print axioms ThermoBlowup.chart_point_stated
#print axioms ThermoBlowup.chart_tail_integral
#print axioms ThermoBlowup.fimiv7_chart_stated
-- DirectHypM: the hypotheses (H1)-(H4) at a general strip width M for the constructed family
#print axioms ThermoBlowup.DirectHyp.toM
#print axioms ThermoBlowup.xi_nonneg_of_cutM
#print axioms ThermoBlowup.eventually_cut_short
#print axioms ThermoBlowup.directHypM_family
-- WeightedEnergyInt: the energy estimates of uc8:energy with Y, Y' polynomially bounded only
#print axioms ThermoBlowup.integrableOn_mul_of_sq_gw
#print axioms ThermoBlowup.gauss_ibp_halfline_int
#print axioms ThermoBlowup.energy_identity_one_int
#print axioms ThermoBlowup.energy_identity_sq_int
#print axioms ThermoBlowup.pairing_identity_one_int
#print axioms ThermoBlowup.pairing_identity_sq_int
#print axioms ThermoBlowup.energy_estimate_one_int
#print axioms ThermoBlowup.energy_estimate_sq_int
#print axioms ThermoBlowup.energy_Dbound_int
-- EnergyFamily: Lemma uc8:energy as stated, for the constructed family
#print axioms ThermoBlowup.PolyGrowth.abs'
#print axioms ThermoBlowup.gw_anti_nonneg
#print axioms ThermoBlowup.reaction_pointwise
#print axioms ThermoBlowup.reaction_major_sq
#print axioms ThermoBlowup.reaction_major_abs
#print axioms ThermoBlowup.reaction_major_hot
#print axioms ThermoBlowup.energy_reaction_lower
#print axioms ThermoBlowup.hot_poly_moment
#print axioms ThermoBlowup.PolyGrowth.sqrt'
#print axioms ThermoBlowup.energy_H_bound
#print axioms ThermoBlowup.energy_regions
#print axioms ThermoBlowup.exp_half_le
#print axioms ThermoBlowup.energyHw_bound
#print axioms ThermoBlowup.energyHw_pointwise
#print axioms ThermoBlowup.uc8_energy_profile
#print axioms ThermoBlowup.uc8Energy_of_hyp
#print axioms ThermoBlowup.uc8_energy_family
-- DirectHypM: the cut facts
#print axioms ThermoBlowup.DirectHypM.cut_ge
#print axioms ThermoBlowup.DirectHypM.Mc_nonneg
-- Actual*M: the direct argument of directv4 at a general strip width Mc (cut Mc log P)
#print axioms ThermoBlowup.hot_reaction_integralM
#print axioms ThermoBlowup.actual_slope_hotM
#print axioms ThermoBlowup.actual_W_lowerM
#print axioms ThermoBlowup.actual_hot1M
#print axioms ThermoBlowup.strip_F_integralM
#print axioms ThermoBlowup.actual_slope_stripM
#print axioms ThermoBlowup.strip_p_boundsM
#print axioms ThermoBlowup.strip_p_closeM
#print axioms ThermoBlowup.actual_strip_endpointM
#print axioms ThermoBlowup.actual_strip_variationM
#print axioms ThermoBlowup.strip_w_closeM
#print axioms ThermoBlowup.row_flux_integrableM
#print axioms ThermoBlowup.actual_G2M
#print axioms ThermoBlowup.alpha_cold_partM
#print axioms ThermoBlowup.alpha_hot_partM
#print axioms ThermoBlowup.actual_alphaM
#print axioms ThermoBlowup.xi_plus_factsM
#print axioms ThermoBlowup.xi_minus_factsM
#print axioms ThermoBlowup.actual_hot_packageM
#print axioms ThermoBlowup.strip_gw_boundsM
#print axioms ThermoBlowup.actual_strip_slopeM
#print axioms ThermoBlowup.actual_forcing_boundM
#print axioms ThermoBlowup.strip_close_arithM
#print axioms ThermoBlowup.actual_strip_derivsM
#print axioms ThermoBlowup.actual_strip_rboundM
#print axioms ThermoBlowup.clRho_nonnegM
#print axioms ThermoBlowup.clKhS_nonnegM
#print axioms ThermoBlowup.clKhG_nonnegM
#print axioms ThermoBlowup.clPc_nonnegM
#print axioms ThermoBlowup.clSt_nonnegM
#print axioms ThermoBlowup.clα₁_nonnegM
#print axioms ThermoBlowup.clγ₁_nonnegM
#print axioms ThermoBlowup.clα₂_nonnegM
#print axioms ThermoBlowup.clα₃_nonnegM
#print axioms ThermoBlowup.clγ₂_nonnegM
#print axioms ThermoBlowup.clKap_nonnegM
#print axioms ThermoBlowup.Kh_leM
#print axioms ThermoBlowup.actual_strip_closeM
#print axioms ThermoBlowup.fuel_volterraM
#print axioms ThermoBlowup.xi_minus_le_oneM
#print axioms ThermoBlowup.mu_coldK_leM
#print axioms ThermoBlowup.actual_cold_lemmaM
#print axioms ThermoBlowup.cold_flux_leM
#print axioms ThermoBlowup.strip_sigma_xiM
#print axioms ThermoBlowup.actual_across_stripM
#print axioms ThermoBlowup.actual_direct_inputsM
#print axioms ThermoBlowup.actual_cold_fuelM
#print axioms ThermoBlowup.actual_cold_tempM
#print axioms ThermoBlowup.actual_hot_uM
#print axioms ThermoBlowup.inv_hRat_leM
#print axioms ThermoBlowup.actual_ampadj_boundsM
#print axioms ThermoBlowup.actual_W_hotM
#print axioms ThermoBlowup.hot2_exp_formsM
#print axioms ThermoBlowup.actual_hot2M
#print axioms ThermoBlowup.actual_hot_pieceM
#print axioms ThermoBlowup.hot_factor_monoM
#print axioms ThermoBlowup.actual_burningM
#print axioms ThermoBlowup.burning_from_inputsM
#print axioms ThermoBlowup.weak_XlowM
#print axioms ThermoBlowup.weak_direct_inputsM
-- ThmBAsymM: Theorem directv4:thm:B at a general strip width
#print axioms ThermoBlowup.cutM_ge
#print axioms ThermoBlowup.cutM_le
#print axioms ThermoBlowup.clRhoM_le_orig
#print axioms ThermoBlowup.clRhoM_le
#print axioms ThermoBlowup.clRhoM_nonneg'
#print axioms ThermoBlowup.clRho'M_le
#print axioms ThermoBlowup.clE1M_le
#print axioms ThermoBlowup.clE1M_nonneg
#print axioms ThermoBlowup.clE2M_le
#print axioms ThermoBlowup.clE2M_nonneg
#print axioms ThermoBlowup.clKhSM_le
#print axioms ThermoBlowup.clKhSM_nonneg'
#print axioms ThermoBlowup.clKhGM_le
#print axioms ThermoBlowup.clKhGM_nonneg'
#print axioms ThermoBlowup.clStM_le
#print axioms ThermoBlowup.clStM_nonneg'
#print axioms ThermoBlowup.clKapM_le
#print axioms ThermoBlowup.clKapM_nonneg'
#print axioms ThermoBlowup.clPcM_le
#print axioms ThermoBlowup.clPcM_nonneg'
#print axioms ThermoBlowup.inv_le_inv_of_regime
#print axioms ThermoBlowup.clα₁M_le
#print axioms ThermoBlowup.clγ₁M_le
#print axioms ThermoBlowup.clγ₁M_nonneg'
#print axioms ThermoBlowup.clα₂M_le
#print axioms ThermoBlowup.clα₂M_nonneg'
#print axioms ThermoBlowup.clα₃M_le
#print axioms ThermoBlowup.clα₄M_le
#print axioms ThermoBlowup.clγ₂M_le
#print axioms ThermoBlowup.clγ₂M_nonneg'
#print axioms ThermoBlowup.clThvM_le
#print axioms ThermoBlowup.clCwM_le
#print axioms ThermoBlowup.clβ₂_le_one
#print axioms ThermoBlowup.clβ₂_nonneg'
#print axioms ThermoBlowup.clC1M_le
#print axioms ThermoBlowup.clC1M_nonneg'
#print axioms ThermoBlowup.clC2M_le
#print axioms ThermoBlowup.clC2M_nonneg'
#print axioms ThermoBlowup.clCwM_nonneg'
#print axioms ThermoBlowup.delta_le
#print axioms ThermoBlowup.thmBQ_facts
#print axioms ThermoBlowup.thmB_small
#print axioms ThermoBlowup.cond_delta
#print axioms ThermoBlowup.cond_α₁
#print axioms ThermoBlowup.cond_α23
#print axioms ThermoBlowup.cond_θ
#print axioms ThermoBlowup.cond_θw
#print axioms ThermoBlowup.cond_hc
#print axioms ThermoBlowup.cond_hCV
#print axioms ThermoBlowup.cond_has
#print axioms ThermoBlowup.cond_fsmall
#print axioms ThermoBlowup.cond_P
#print axioms ThermoBlowup.thmB_conditionsM
-- ThmBRowM: Theorem directv4:thm:B at a general strip width
#print axioms ThermoBlowup.RowODE.smul
#print axioms ThermoBlowup.RowGrowth.smul
#print axioms ThermoBlowup.thmBD_ge
#print axioms ThermoBlowup.regime_of_hypM
#print axioms ThermoBlowup.mu_le_one_of_hypM
#print axioms ThermoBlowup.gw_one
#print axioms ThermoBlowup.nuPm_ge
#print axioms ThermoBlowup.cut_eps_facts
#print axioms ThermoBlowup.thmB_X_le
#print axioms ThermoBlowup.thmBY_facts
#print axioms ThermoBlowup.sv_arith
#print axioms ThermoBlowup.burn_arith
#print axioms ThermoBlowup.sqrt_a_m1_le
#print axioms ThermoBlowup.thmB_coef_Y
#print axioms ThermoBlowup.thmB_sv_rhs
#print axioms ThermoBlowup.thmB_Sg_rhs
#print axioms ThermoBlowup.thmB_cold_rhs
#print axioms ThermoBlowup.thmB_strip_rhs
#print axioms ThermoBlowup.thmB_hot_rhs
#print axioms ThermoBlowup.thmB_unit
#print axioms ThermoBlowup.integral_scale_sq
#print axioms ThermoBlowup.integrableOn_scale_sq
#print axioms ThermoBlowup.thmB_row
#print axioms ThermoBlowup.inv_sq_le_mu
#print axioms ThermoBlowup.expZ_le
#print axioms ThermoBlowup.exp_L_le
#print axioms ThermoBlowup.clPsiMM_le
#print axioms ThermoBlowup.clCsgM_le
#print axioms ThermoBlowup.cond_θv
#print axioms ThermoBlowup.thmB_svB_rhs
#print axioms ThermoBlowup.thmB_row_c
-- ThmBFamilyM: Theorem directv4:thm:B at a general strip width
#print axioms ThermoBlowup.rpow_cut_half_eq
#print axioms ThermoBlowup.mu_le_of_hypM
#print axioms ThermoBlowup.hypE_setupM
#print axioms ThermoBlowup.thmB_family_setup
#print axioms ThermoBlowup.directv4_thmB_family
#print axioms ThermoBlowup.directv4_thmB_c_family
-- StripAlphaM: Lemma directv4:lem:strip at a general strip width
#print axioms ThermoBlowup.actual_strip_alphaM
-- StripAlphaFamilyM: Lemma directv4:lem:strip at a general strip width
#print axioms ThermoBlowup.thmB_X_le'
#print axioms ThermoBlowup.strip_T_rhs
#print axioms ThermoBlowup.strip_alpha_row
#print axioms ThermoBlowup.rpow_two_sub_eq
#print axioms ThermoBlowup.directv4_strip_family
-- AlphaPreM: Lemma directv4:lem:alpha at a general strip width, before the absorption
#print axioms ThermoBlowup.actual_alpha_preM
-- AlphaSharpM: Lemma directv4:lem:alpha (the sharp form) at a general strip width
#print axioms ThermoBlowup.actual_strip_hotM
#print axioms ThermoBlowup.alpha_absorb_sharp
#print axioms ThermoBlowup.alpha_a1_arith
#print axioms ThermoBlowup.alpha_a2_arith
#print axioms ThermoBlowup.alpha_a3_arith
#print axioms ThermoBlowup.alpha_dE_le
#print axioms ThermoBlowup.alpha_coeffs_le
#print axioms ThermoBlowup.alpha_final_sharp
#print axioms ThermoBlowup.alpha_sharp_unit
#print axioms ThermoBlowup.alpha_sharp_row
#print axioms ThermoBlowup.rpow_three_sub_eq
#print axioms ThermoBlowup.alpha_divide
#print axioms ThermoBlowup.alpha_family_strip_arith
#print axioms ThermoBlowup.alpha_family_sharp_arith
#print axioms ThermoBlowup.thmB_family_setup_unif
#print axioms ThermoBlowup.directv4_alpha_family
-- ColdSharpM: Lemma directv4:lem:cold (sharp) at a general strip width
#print axioms ThermoBlowup.coldI_tail_le
#print axioms ThermoBlowup.coldK_one_le_four
#print axioms ThermoBlowup.mu_coldK_le_sharpM
#print axioms ThermoBlowup.actual_cold_sharpM
#print axioms ThermoBlowup.cold_sharp_conditions
#print axioms ThermoBlowup.actual_cold_sharp_row
#print axioms ThermoBlowup.cold_centre_const
#print axioms ThermoBlowup.cold_G_le
#print axioms ThermoBlowup.cold_C0mu_le
#print axioms ThermoBlowup.directv4_cold_family
-- CPFrameFamily: Lemma centralprojv4:frame for the constructed family
#print axioms ThermoBlowup.frameD_commonProj_eq
#print axioms ThermoBlowup.norm_op_frameD_le
#print axioms ThermoBlowup.frame_pole_arith
#print axioms ThermoBlowup.centralprojv4_frame_family
-- HighCoeffStated: Lemma highv4:coefficients for the constructed family
#print axioms ThermoBlowup.innerF_le_self
#print axioms ThermoBlowup.AsmFacts.Fa_weight_pointwise
#print axioms ThermoBlowup.integral_comp_pin
#print axioms ThermoBlowup.pin_prod_continuous
#print axioms ThermoBlowup.pin_prod_hasCompactSupport
#print axioms ThermoBlowup.pin_prod_integrable
#print axioms ThermoBlowup.pin_setIntegral_eq
#print axioms ThermoBlowup.deriv_innerTheta_eq
#print axioms ThermoBlowup.pin_raw_close
#print axioms ThermoBlowup.pin_raw_bound
#print axioms ThermoBlowup.rpow_quarter_bound
#print axioms ThermoBlowup.two_a_mass_le
#print axioms ThermoBlowup.log_mul_le_half
#print axioms ThermoBlowup.pin_eps_arith
#print axioms ThermoBlowup.source_row_bound
#print axioms ThermoBlowup.pin_normalisation
#print axioms ThermoBlowup.pinRaw_bound
#print axioms ThermoBlowup.AsmFacts.cold_tail_le
#print axioms ThermoBlowup.AsmFacts.hc_weighted
#print axioms ThermoBlowup.AsmFacts.hc_main
#print axioms ThermoBlowup.highv4_coefficients_family
-- HighInverseFamily: Lemma highv4:inverse for the constructed family
#print axioms ThermoBlowup.rpow_quarter_pow_four
#print axioms ThermoBlowup.rpow_neg_three_quarters
#print axioms ThermoBlowup.fourth_root_bound
#print axioms ThermoBlowup.div_le_sqrt_rpow
#print axioms ThermoBlowup.IM_sub_one_le
#print axioms ThermoBlowup.exp_quarter_IM_le
#print axioms ThermoBlowup.AsmFacts.log_P_le_a
#print axioms ThermoBlowup.AsmFacts.exp_half_le_P
#print axioms ThermoBlowup.AsmFacts.a_t_le
#print axioms ThermoBlowup.AsmFacts.mInv_IM_le
#print axioms ThermoBlowup.AsmFacts.hi_main
#print axioms ThermoBlowup.highv4_inverse_family
-- ThermalWide: the thermal resolvent on greenV4:region and Corollary greenV4:bracket
#print axioms ThermoBlowup.WideZ.den_lower
#print axioms ThermoBlowup.WideZ.strip
#print axioms ThermoBlowup.freeResolventW_eq
#print axioms ThermoBlowup.resolventW_right_inverse
#print axioms ThermoBlowup.resolventW_left_inverse
#print axioms ThermoBlowup.adjoint_freeResolventW
#print axioms ThermoBlowup.formNormSq_freeResolventW_le
#print axioms ThermoBlowup.freeResolventW_kernel_row
#print axioms ThermoBlowup.freeResolventW_kernel_col
#print axioms ThermoBlowup.green_thermal_dualW
#print axioms ThermoBlowup.green_thermal_point_kernelW
#print axioms ThermoBlowup.green_thermal_kernel_continuousW
#print axioms ThermoBlowup.thermal_col_repr
#print axioms ThermoBlowup.thermal_kernel_series
#print axioms ThermoBlowup.thermal_kernel_symm
#print axioms ThermoBlowup.inner_integrand_integrableOn
#print axioms ThermoBlowup.green_bracket_formula
#print axioms ThermoBlowup.bracket_arith
#print axioms ThermoBlowup.exp_eq_sqrt_ouW_ratio
#print axioms ThermoBlowup.greenV4_bracket_wide
#print axioms ThermoBlowup.greenV4_scalar_thermal_wide
-- LowKernelsFamily: Lemma lowv4:kernels for the constructed family
#print axioms ThermoBlowup.le_of_pow4
#print axioms ThermoBlowup.le_of_pow8
#print axioms ThermoBlowup.mulOp_congr_bound
#print axioms ThermoBlowup.quarter_pow_four
#print axioms ThermoBlowup.annulus_kernels
#print axioms ThermoBlowup.quarter_pow_div
#print axioms ThermoBlowup.lowv4_kernels_family
-- HSTransport: basis independence and unitary transport of Hilbert–Schmidt norms, the exact inner unitary
#print axioms ThermoBlowup.enorm_sq_eq_ofReal
#print axioms ThermoBlowup.enorm_sq_eq_ofReal'
#print axioms ThermoBlowup.enorm_sq_tsum
#print axioms ThermoBlowup.tsum_enorm_adjoint
#print axioms ThermoBlowup.tsum_enorm_indep
#print axioms ThermoBlowup.isHS_iff_enorm
#print axioms ThermoBlowup.hsNorm_eq_enorm
#print axioms ThermoBlowup.isHS_indep
#print axioms ThermoBlowup.hsNorm_indep
#print axioms ThermoBlowup.hbMap_apply
#print axioms ThermoBlowup.conjOp_apply
#print axioms ThermoBlowup.conjOp_sub
#print axioms ThermoBlowup.conjOp_comp
#print axioms ThermoBlowup.adjoint_conjOp
#print axioms ThermoBlowup.isHS_conjOp
#print axioms ThermoBlowup.hsNorm_conjOp
#print axioms ThermoBlowup.xIn_etaIn
#print axioms ThermoBlowup.etaIn_xIn
#print axioms ThermoBlowup.xIn_pos_iff
#print axioms ThermoBlowup.etaIn_image
#print axioms ThermoBlowup.etaIn_injective
#print axioms ThermoBlowup.hasDerivAt_etaIn
#print axioms ThermoBlowup.measurable_xIn
#print axioms ThermoBlowup.measurable_etaIn
#print axioms ThermoBlowup.lintegral_etaIn
#print axioms ThermoBlowup.xIn_preimage_null
#print axioms ThermoBlowup.ae_comp_xIn
#print axioms ThermoBlowup.etaIn_preimage_null
#print axioms ThermoBlowup.ae_comp_etaIn
#print axioms ThermoBlowup.lintegral_uAff
#print axioms ThermoBlowup.lintegral_vAff
#print axioms ThermoBlowup.memLp_uAff
#print axioms ThermoBlowup.memLp_vAff
#print axioms ThermoBlowup.uAff_vAff
#print axioms ThermoBlowup.affL_ae
#print axioms ThermoBlowup.affL_surjective
#print axioms ThermoBlowup.affU_ae
#print axioms ThermoBlowup.affU_symm_ae
#print axioms ThermoBlowup.conjOp_mulOp
-- GreenTailsHS: Corollary greenV4:tails (operator statement, general weight)
#print axioms ThermoBlowup.parseval_hasSum'
#print axioms ThermoBlowup.Lp_aestronglyMeasurable_restrict
#print axioms ThermoBlowup.hs_sum_columns
#print axioms ThermoBlowup.isHS_of_sum_le
#print axioms ThermoBlowup.adjoint_mulOp'
#print axioms ThermoBlowup.indOne_measurable
#print axioms ThermoBlowup.abs_indOne_le
#print axioms ThermoBlowup.indOne_mem01
#print axioms ThermoBlowup.one_sub_indOne_sq
#print axioms ThermoBlowup.indOne_nonneg
#print axioms ThermoBlowup.indOne_le_one
#print axioms ThermoBlowup.tail_hs
#print axioms ThermoBlowup.bracket_tail_hs
#print axioms ThermoBlowup.AsmFacts.tail_mass_cv
#print axioms ThermoBlowup.mulOp_congr_fun
#print axioms ThermoBlowup.conjOp_sandOp
#print axioms ThermoBlowup.indOne_preimage_etaIn
#print axioms ThermoBlowup.conjOp_cutOp
#print axioms ThermoBlowup.tail_hs_eta
#print axioms ThermoBlowup.integral_Ioi_xIn
#print axioms ThermoBlowup.sqrt_ouW_div
#print axioms ThermoBlowup.eta_kernel
#print axioms ThermoBlowup.greenV4_tails_eta
-- GreenTailsHSFamily: Corollary greenV4:tails for the constructed family
#print axioms ThermoBlowup.AsmFacts.tailS_sq
#print axioms ThermoBlowup.AsmFacts.continuous_R_max
#print axioms ThermoBlowup.AsmFacts.measurable_tailS
#print axioms ThermoBlowup.AsmFacts.tailS_bdd
#print axioms ThermoBlowup.AsmFacts.tailS_int
#print axioms ThermoBlowup.AsmFacts.tailS_eta
#print axioms ThermoBlowup.AsmFacts.tailS_mass_all
#print axioms ThermoBlowup.AsmFacts.tailS_mass_cut
#print axioms ThermoBlowup.AsmFacts.tailM_log
#print axioms ThermoBlowup.tails_arith1
#print axioms ThermoBlowup.tails_arith2
#print axioms ThermoBlowup.greenV4_tails_family_hs
-- HSPieces: Hilbert–Schmidt bounds from rows and adjoint columns
#print axioms ThermoBlowup.hsNorm_add_le
#print axioms ThermoBlowup.hsNorm_adjoint
#print axioms ThermoBlowup.isHS_adjoint_iff
#print axioms ThermoBlowup.expq_sq_ouW
#print axioms ThermoBlowup.hs_of_adjoint_cols
#print axioms ThermoBlowup.norm_sq_conjRep
#print axioms ThermoBlowup.point_bessel
#print axioms ThermoBlowup.hs_of_pieces
-- CPColumnHS: the localized fuel column in Hilbert–Schmidt form
#print axioms ThermoBlowup.colFac_split
#print axioms ThermoBlowup.colKc_nonneg
#print axioms ThermoBlowup.column_strip_pieces
#print axioms ThermoBlowup.coeFn_hermite_finsum
#print axioms ThermoBlowup.column_full_hs
#print axioms ThermoBlowup.column_core_hs
-- CPPocketColumnHS: the Hilbert–Schmidt column on the pocket annulus
#print axioms ThermoBlowup.pocket_column_at_hs
-- CPFuelColumnFamily: Lemma centralprojv4:fuelcolumn for the constructed family
#print axioms ThermoBlowup.centralprojv4_fuelcolumn_family
-- LowOuterValues: Lemma lowv4:outer, values and inverses of the outer solutions
#print axioms ThermoBlowup.hasDerivAt_log_norm
#print axioms ThermoBlowup.log_norm_growth
#print axioms ThermoBlowup.lowv4_even_values
#print axioms ThermoBlowup.deriv_growth
#print axioms ThermoBlowup.log_tricomiMod
#print axioms ThermoBlowup.tricomiMod_pos
#print axioms ThermoBlowup.hasDerivAt_log_tricomi
#print axioms ThermoBlowup.lowv4_thermal_values
-- RedBlockP: Theorem lowv4:theorem with the error N(a)/P
#print axioms ThermoBlowup.expq_mul_self
#print axioms ThermoBlowup.ae_restrict_Ioi_of_ouMeasure
#print axioms ThermoBlowup.l1_window_le
#print axioms ThermoBlowup.kernel_const_le
#print axioms ThermoBlowup.therm_point_L1
#print axioms ThermoBlowup.therm_deriv_L1
#print axioms ThermoBlowup.hot_term_NF
#print axioms ThermoBlowup.red_block_core_P
-- RedOpNormP: Theorem lowv4:theorem with the error N(a)/P
#print axioms ThermoBlowup.blockErrP_nonneg
#print axioms ThermoBlowup.red_opnorm_core_P
#print axioms ThermoBlowup.red_opnorm_P
-- RedFamilyP: Theorem lowv4:theorem with the error N(a)/P
#print axioms ThermoBlowup.blockErrP_le
#print axioms ThermoBlowup.tailErrL1_le_P
#print axioms ThermoBlowup.reduction_error_eventually_P
#print axioms ThermoBlowup.log_le_of_le_sqrt_exp
#print axioms ThermoBlowup.family_reduction_at_P
#print axioms ThermoBlowup.lowv4_annulus_family_P
-- LowTheoremP: Theorem lowv4:theorem with the error N(a)/P
#print axioms ThermoBlowup.region_count_uniform
#print axioms ThermoBlowup.lowv4_theorem_family
-- LowOuterValues: Lemma fixedlowv4:localized, the even free solution polynomially bounded on [0,2]
#print axioms ThermoBlowup.lowv4_even_bound
-- FLColumnHS: Lemma fixedlowv4:localized, the column with a ratio constant
#print axioms ThermoBlowup.colFacR_split
#print axioms ThermoBlowup.colKcR_nonneg
#print axioms ThermoBlowup.column_integral_pieces
#print axioms ThermoBlowup.column_strip_fl_pieces
#print axioms ThermoBlowup.column_full_fl_hs
-- FLAnnulusCore: Lemma fixedlowv4:localized, the column on the low annulus
#print axioms ThermoBlowup.fl_robin_small_B
#print axioms ThermoBlowup.fl_coldDelta_le_B
#print axioms ThermoBlowup.fl_coldTr_le_B
#print axioms ThermoBlowup.fl_colFacR_le_B
#print axioms ThermoBlowup.fl_column_core_hs
-- FLAnnulusAt: Lemma fixedlowv4:localized, the column at the family scale
#print axioms ThermoBlowup.fl_column_annulus_at
-- FLAnnulusRatio: Lemma fixedlowv4:localized, the Kummer ratio on the low annulus
#print axioms ThermoBlowup.isCompact_ratioSet
#print axioms ThermoBlowup.fl_free_ratio
-- FLRows: Lemma fixedlowv4:localized, the rows and the scalar norms
#print axioms ThermoBlowup.rint_window_le
#print axioms ThermoBlowup.window_rint_le
#print axioms ThermoBlowup.hs_sr_rows
#print axioms ThermoBlowup.formNormSq_add_le2
#print axioms ThermoBlowup.fl_point_bounds
-- FLLocalized: Lemma fixedlowv4:localized for the constructed family
#print axioms ThermoBlowup.inv_norm_le_of
#print axioms ThermoBlowup.rowΓ_le
#print axioms ThermoBlowup.sqrt_sqrt_div_le
#print axioms ThermoBlowup.row𝒦_le
#print axioms ThermoBlowup.hsNorm_sub_le'
#print axioms ThermoBlowup.fl_norms_le
#print axioms ThermoBlowup.fl_col_const_le
#print axioms ThermoBlowup.fl_total_reaction
#print axioms ThermoBlowup.fixedlowv4_localized_family
-- FLResAnnulus: Theorem fixedlowv4:resolvent for the constructed family
#print axioms ThermoBlowup.fl_res_point
#print axioms ThermoBlowup.dist_root_ge
#print axioms ThermoBlowup.le_of_dist_mul_le
#print axioms ThermoBlowup.fl_res_const_le
#print axioms ThermoBlowup.kc_small
#print axioms ThermoBlowup.fixedlowv4_resolvent_annulus_family
#print axioms ThermoBlowup.b_of_z
#print axioms ThermoBlowup.rieszP_norm_le_of
#print axioms ThermoBlowup.fixedlowv4_resolvent_family_full
-- PocketKernels: Lemma pocketv4:kernels for the constructed family
#print axioms ThermoBlowup.qpow_facts
#print axioms ThermoBlowup.le_of_pow_four_le
#print axioms ThermoBlowup.le_of_pow_eight_le
#print axioms ThermoBlowup.fuel_point_arith
#print axioms ThermoBlowup.mixed_pow_le
#print axioms ThermoBlowup.therm_row_arith
#print axioms ThermoBlowup.fuel_row_arith
#print axioms ThermoBlowup.therm_point_arith
#print axioms ThermoBlowup.therm_local_arith
#print axioms ThermoBlowup.residue_arith
#print axioms ThermoBlowup.window_log_arith
#print axioms ThermoBlowup.pocketv4_kernels_family
-- BurnLowEnergy: Lemma burnlowv4:scalar, equation burnlowv4:Eenergy
#print axioms ThermoBlowup.norm_sq_mulOp_ouRep
#print axioms ThermoBlowup.fuel_energy_le
#print axioms ThermoBlowup.re_inner_neg_le_of_resolvent'
#print axioms ThermoBlowup.re_inner_neg_le_of_resolvent
#print axioms ThermoBlowup.re_inner_neg_le_of_adjoint
#print axioms ThermoBlowup.le_of_sq_le_mul_add
#print axioms ThermoBlowup.energy_arith
#print axioms ThermoBlowup.burnlowv4_energy_family
-- LowGreen6/LowGreen7: the native Green function on the low contour (LowNative)
#print axioms ThermoBlowup.SectorGreen.LowNative.low_coerW
#print axioms ThermoBlowup.SectorGreen.LowNative.low_boundW
#print axioms ThermoBlowup.SectorGreen.LowNative.κsq_le_W₀
#print axioms ThermoBlowup.SectorGreen.LowNative.low_green_weak
#print axioms ThermoBlowup.SectorGreen.LowNative.low_green_symm
#print axioms ThermoBlowup.SectorGreen.LowNative.low_green_continuous
#print axioms ThermoBlowup.SectorGreen.LowNative.Ctr_pos
#print axioms ThermoBlowup.SectorGreen.LowNative.norm_frak
#print axioms ThermoBlowup.SectorGreen.LowNative.Cut.ell_le
#print axioms ThermoBlowup.SectorGreen.LowNative.W₀_ge_ch
#print axioms ThermoBlowup.SectorGreen.LowNative.low_anchored_trace
#print axioms ThermoBlowup.SectorGreen.LowNative.low_native_core
#print axioms ThermoBlowup.SectorGreen.LowNative.low_green_at
#print axioms ThermoBlowup.SectorGreen.LowNative.const_le
#print axioms ThermoBlowup.SectorGreen.LowNative.re_W
#print axioms ThermoBlowup.GreenIdent.low_row_energy
#print axioms ThermoBlowup.GreenIdent.low_green_solution
-- LowCut: the native transform on the low contour
#print axioms ThermoBlowup.CutIdent.low_memLp_dEta
#print axioms ThermoBlowup.CutIdent.low_memLp_wEta
#print axioms ThermoBlowup.CutIdent.low_memLp_fEta
#print axioms ThermoBlowup.CutIdent.low_W_eq_cpot
#print axioms ThermoBlowup.CutIdent.low_wEta_ftc
#print axioms ThermoBlowup.CutIdent.low_dEta_flux
-- LowLocal1: local classical solutions and the cold Robin estimate for cut sources
#print axioms ThermoBlowup.ouGen_classical_loc
#print axioms ThermoBlowup.commonOp_classical_ae_loc
#print axioms ThermoBlowup.fuel_sol_classical_loc
#print axioms ThermoBlowup.fuel_cold_robin_loc
-- LowLocal2/LowLocal3/BurnLowLocal: the solution-level local rows on the low contour
#print axioms ThermoBlowup.GreenIdent.low_cut_xx_ge
#print axioms ThermoBlowup.GreenIdent.low_gauge_le
#print axioms ThermoBlowup.GreenIdent.low_conjRep_eq
#print axioms ThermoBlowup.GreenIdent.low_robin_theta
#print axioms ThermoBlowup.GreenIdent.low_source_energy
#print axioms ThermoBlowup.GreenIdent.low_local_row
#print axioms ThermoBlowup.GreenIdent.le_two_of_le_add_mul
#print axioms ThermoBlowup.GreenIdent.integral_ouW_rep
#print axioms ThermoBlowup.GreenIdent.low_split_row
#print axioms ThermoBlowup.GreenIdent.burnlow_local_SE_at
-- BurnLowLocalFam: Lemma burnlowv4:scalar, equation burnlowv4:local, the sqrt(E) rows for the constructed family
#print axioms ThermoBlowup.norm_ouRep_eq_conj
#print axioms ThermoBlowup.gauss_window_le
#print axioms ThermoBlowup.log_le_a_of_Pstar
#print axioms ThermoBlowup.burnlow_eps_arith
#print axioms ThermoBlowup.burnlow_poly_arith
#print axioms ThermoBlowup.burnlow_local_final
#print axioms ThermoBlowup.burnlowv4_local_SE_family
-- BurnLowLocalR/BurnLowLocalRFam: Lemma burnlowv4:scalar, equation burnlowv4:local, the sqrt(r) rows for the constructed family
#print axioms ThermoBlowup.GreenIdent.burnlow_local_split_at
#print axioms ThermoBlowup.burnlow_a6_arith
#print axioms ThermoBlowup.burnlow_local_final_r
#print axioms ThermoBlowup.burnlowv4_local_Sr_family
-- LowAgmon1/LowAgmon2 (Helper B, round 9, Task Q1): the Agmon weighted energy of the low native Green function
#print axioms ThermoBlowup.LowAgmon.paper_condition
#print axioms ThermoBlowup.LowAgmon.low_weighted_energy
#print axioms ThermoBlowup.LowAgmon.low_hot
#print axioms ThermoBlowup.LowAgmon.low_far
#print axioms ThermoBlowup.LowAgmon.low_far_common
#print axioms ThermoBlowup.LowAgmon.low_L1
#print axioms ThermoBlowup.LowAgmon.low_L2
#print axioms ThermoBlowup.LowAgmon.low_weighted_row_adjoint_ell
#print axioms ThermoBlowup.LowAgmon.low_weighted_row_adjoint
#print axioms ThermoBlowup.LowAgmon.low_weighted_row_frak
-- BurnLowREnergy1-3 (Helper B, round 9, Task Q2): Lemma burnlowv4:scalar, equation burnlowv4:renergy
#print axioms ThermoBlowup.BurnLowREnergy.column_delta_tendsto
#print axioms ThermoBlowup.BurnLowREnergy.point_source_energy
#print axioms ThermoBlowup.BurnLowREnergy.hs_base_eq_lintegral_columns
#print axioms ThermoBlowup.BurnLowREnergy.hs_mult_eq_lintegral_columns
#print axioms ThermoBlowup.BurnLowREnergy.tsum_formNormSq_eq_lintegral_columns
#print axioms ThermoBlowup.BurnLowREnergy.window_diag_bound
#print axioms ThermoBlowup.BurnLowREnergy.burnlow_renergy_at
#print axioms ThermoBlowup.BurnLowREnergy.burnlowv4_renergy_family
-- TransRed1-4 (Helper B, round 9, Task Q3): Theorem transv4:theorem on the strip Re z >= -a/16
#print axioms ThermoBlowup.TransRed.trans_thermal_global
#print axioms ThermoBlowup.TransRed.trans_fuel_global
#print axioms ThermoBlowup.TransRed.trans_bracket_global
#print axioms ThermoBlowup.TransRed.trans_outer_package
#print axioms ThermoBlowup.TransRed.fuel_cold_robin_trans
#print axioms ThermoBlowup.TransRed.trans_fuel_block
#print axioms ThermoBlowup.TransRed.trans_block_core
#print axioms ThermoBlowup.TransRed.mem_nonEig_commonLin_trans
#print axioms ThermoBlowup.TransRed.trans_opnorm
#print axioms ThermoBlowup.TransRed.thresholdOp_selfAdjoint
#print axioms ThermoBlowup.TransRed.thresholdOp_rank_one_unit_exists
#print axioms ThermoBlowup.TransRed.thresholdOp_rank_one_unit
#print axioms ThermoBlowup.TransRed.trans_inverse_at
#print axioms ThermoBlowup.TransRed.trans_inverse_schur_at
#print axioms ThermoBlowup.TransRed.trans_reduction_error_eventually
#print axioms ThermoBlowup.TransRed.transv4_family_uniform
#print axioms ThermoBlowup.TransRed.transv4_family
-- DepthBarrierP: the depth barrier with moving parameters (coldtrajv5:Gcompare, coldtrajv5:Gtime)
#print axioms ThermoBlowup.depthPhiA_le
#print axioms ThermoBlowup.depthBarrier_curve_hasDerivAt
#print axioms ThermoBlowup.depth_le_depthBarrier
#print axioms ThermoBlowup.depthBarrier_le_depth
-- ColdDepthCmp: the comparison step of Theorem coldtrajv5:depth
#print axioms ThermoBlowup.semilinear_comparison_interval_open
#print axioms ThermoBlowup.depth_super_arith
#print axioms ThermoBlowup.depth_comparison
-- ColdDepthFacts: the reference estimates on the cold interval for the constructed family
#print axioms ThermoBlowup.thermal_flux_bounds
#print axioms ThermoBlowup.cold_depth_shape
#print axioms ThermoBlowup.wmax_calW
#print axioms ThermoBlowup.AsmFacts.cold_scales
#print axioms ThermoBlowup.AsmFacts.cold_zeta_facts
#print axioms ThermoBlowup.mu_scale_bound
#print axioms ThermoBlowup.cold_facts
-- ColdDepthArith: pointwise forcing and reaction estimates on the cold interval
#print axioms ThermoBlowup.eventually_poly_le_rpow
#print axioms ThermoBlowup.cold_small_arith
#print axioms ThermoBlowup.cold_exponent_bound
#print axioms ThermoBlowup.cold_reaction_bound
#print axioms ThermoBlowup.cold_reaction_rpow
#print axioms ThermoBlowup.rawExp_lipschitz
#print axioms ThermoBlowup.cold_forcing_arith
-- ColdDepthFamily: Theorem coldtrajv5:depth for the constructed family
#print axioms ThermoBlowup.cold_chart_derivs
#print axioms ThermoBlowup.cold_barrier_bounds
#print axioms ThermoBlowup.cold_thresholds
#print axioms ThermoBlowup.cold_depth_forcing
#print axioms ThermoBlowup.coldtrajv5_depth_family
#print axioms ThermoBlowup.even_fun_derivs
#print axioms ThermoBlowup.polynomial_envelope
#print axioms ThermoBlowup.coldtrajv5_depth_family_even
-- BurnRows1 (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.frameB_form_bound
#print axioms ThermoBlowup.BurnRows.norm_frameB_le
#print axioms ThermoBlowup.BurnRows.physGamma_hermite
#print axioms ThermoBlowup.BurnRows.frameKernel_hermite
#print axioms ThermoBlowup.BurnRows.frameB_identity
#print axioms ThermoBlowup.BurnRows.burnlow_hotrow
#print axioms ThermoBlowup.BurnRows.hot_integral_bound
#print axioms ThermoBlowup.BurnRows.burnlow_frame_local_at
#print axioms ThermoBlowup.BurnRows.burnlowv4_frame_family
-- BurnRows2 (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.burning_elim_eq
#print axioms ThermoBlowup.BurnRows.burnlow_contour_at
#print axioms ThermoBlowup.BurnRows.ouRep_cauchyRes_fst
#print axioms ThermoBlowup.BurnRows.ouRep_cauchyRes_snd
#print axioms ThermoBlowup.BurnRows.cauchyRes_halfDisc_bounds
#print axioms ThermoBlowup.BurnRows.cauchyRes_pinProj_halfDisc_bounds
#print axioms ThermoBlowup.BurnRows.refCol_pairFormDomain
#print axioms ThermoBlowup.BurnRows.refCol_y0Norm_le
#print axioms ThermoBlowup.BurnRows.burnlowv4_theorem_family
-- BurnRows3a (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.coupled_res_classical
#print axioms ThermoBlowup.BurnRows.fuel_res_classical
#print axioms ThermoBlowup.BurnRows.ode_deriv_bound_on_interval
#print axioms ThermoBlowup.BurnRows.ode_weighted_endpoint_deriv
#print axioms ThermoBlowup.BurnRows.hot_kato_barrier
#print axioms ThermoBlowup.BurnRows.remote_hot_tail_ibp
#print axioms ThermoBlowup.BurnRows.inner_constant_sum
#print axioms ThermoBlowup.BurnRows.inner_wronskian_identity
#print axioms ThermoBlowup.BurnRows.inner_reduction_of_order
-- BurnRows3b (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.ouGen_classical_Ioo
#print axioms ThermoBlowup.BurnRows.fuel_sol_classical_Ioo
#print axioms ThermoBlowup.BurnRows.fuel_cold_extend_at
#print axioms ThermoBlowup.BurnRows.fuel_hot_extend_at
#print axioms ThermoBlowup.BurnRows.prelow_amplitude_point
#print axioms ThermoBlowup.BurnRows.low_z0_extended_columns_family
#print axioms ThermoBlowup.BurnRows.prelow_local_amplitude_family
-- BurnRows3c (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.coarse_bound_on_three
#print axioms ThermoBlowup.BurnRows.prelow_step2_hot_and_remote
#print axioms ThermoBlowup.BurnRows.prelow_step3_and_4_point
#print axioms ThermoBlowup.BurnRows.prelow_step5_weighted_fuel
-- BurnRows3 (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.compact_thickening_annulus
#print axioms ThermoBlowup.BurnRows.prelowv4_theorem_family
-- SpecChain2 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.sector_recessive_package
#print axioms ThermoBlowup.SpecChain.main_term_bound_sharp
#print axioms ThermoBlowup.SpecChain.sector_block_fuel
#print axioms ThermoBlowup.SpecChain.sector_block_core
#print axioms ThermoBlowup.SpecChain.sector_opnorm
-- TransRedW1 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.TransRedW.mem_nonEig_ouGenLin_wide
#print axioms ThermoBlowup.TransRedW.therm_norm_wide
#print axioms ThermoBlowup.TransRedW.therm_sup_rep_wide
#print axioms ThermoBlowup.TransRedW.trans_thermal_global_wide
#print axioms ThermoBlowup.TransRedW.therm_point_L1_wide
#print axioms ThermoBlowup.TransRedW.trans_outer_package_wide
#print axioms ThermoBlowup.TransRedW.trans_riccati_diff_wide
#print axioms ThermoBlowup.TransRedW.fuel_cold_robin_wide
#print axioms ThermoBlowup.TransRedW.far_norm_gauge_wide
-- TransRedW2 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.TransRedW.trans_fuel_block_wide
#print axioms ThermoBlowup.TransRedW.trans_hot_term_NF_wide
#print axioms ThermoBlowup.TransRedW.trans_block_core_wide
-- TransRedW3 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.TransRedW.trans_opnorm_wide
#print axioms ThermoBlowup.TransRedW.trans_inverse_at_wide
#print axioms ThermoBlowup.TransRedW.trans_inverse_schur_at_wide
#print axioms ThermoBlowup.TransRedW.trans_reduction_error_eventually_wide
#print axioms ThermoBlowup.TransRedW.transv4_family_wide_uniform
#print axioms ThermoBlowup.TransRedW.transv4_family_wide
#print axioms ThermoBlowup.TransRedW.transv4_family_strip
-- SpecChain3 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.sector_cutRows_of_data
#print axioms ThermoBlowup.SpecChain.sector_inverse_at
#print axioms ThermoBlowup.SpecChain.sector_inverse_schur_at
#print axioms ThermoBlowup.SpecChain.sector_error_eventually
#print axioms ThermoBlowup.SpecChain.sectorcoupledv4_reduction_family
-- SpecChain4 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.largeinterv4_lower_family
-- SpecChain5 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.frameOp_eq_kOp
#print axioms ThermoBlowup.SpecChain.frameOp_formNormSq_le
#print axioms ThermoBlowup.SpecChain.kOp_point_bound
#print axioms ThermoBlowup.SpecChain.cold_ratio_inter
#print axioms ThermoBlowup.SpecChain.cold_L2_of_wronskian
#print axioms ThermoBlowup.SpecChain.hot_L2_of_far_gauge
#print axioms ThermoBlowup.SpecChain.column_strip_of_fW
#print axioms ThermoBlowup.SpecChain.inter_column_full
#print axioms ThermoBlowup.SpecChain.trans_column_bound
#print axioms ThermoBlowup.SpecChain.sector_column_bound
-- BurnRows4a (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.interframev4_kernel
#print axioms ThermoBlowup.BurnRows.sector_point_source_energy
#print axioms ThermoBlowup.BurnRows.sector_hs_r_at
#print axioms ThermoBlowup.BurnRows.burninterv4_scalar_family
-- BurnRows4 (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.refCol_y0_pin_family
#print axioms ThermoBlowup.BurnRows.burning_elim_eq_sector
#print axioms ThermoBlowup.BurnRows.burninter_point_at
#print axioms ThermoBlowup.BurnRows.cauchyRes_T_out
#print axioms ThermoBlowup.BurnRows.resolvent_mul_rieszP_out
#print axioms ThermoBlowup.BurnRows.resolvent_mul_one_sub_rieszP_out
#print axioms ThermoBlowup.BurnRows.ouRep_cauchyRes_out_fst
#print axioms ThermoBlowup.BurnRows.ouRep_cauchyRes_out_snd
#print axioms ThermoBlowup.BurnRows.cauchyRes_out_bounds
#print axioms ThermoBlowup.BurnRows.clm_iteratedDeriv
#print axioms ThermoBlowup.BurnRows.iteratedDeriv_resolvent_props
#print axioms ThermoBlowup.BurnRows.resolvent_cauchy_deriv_bounds
#print axioms ThermoBlowup.BurnRows.filtered_cauchy_deriv_bounds
#print axioms ThermoBlowup.BurnRows.burninterv4_theorem_family
-- BurnRows5a (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.StripNative.strip_coerW
#print axioms ThermoBlowup.BurnRows.StripNative.strip_boundW
#print axioms ThermoBlowup.BurnRows.StripNative.strip_green_symm
#print axioms ThermoBlowup.BurnRows.StripNative.strip_native_core
#print axioms ThermoBlowup.BurnRows.StripNative.strip_row_energy
#print axioms ThermoBlowup.BurnRows.StripNative.strip_green_solution
#print axioms ThermoBlowup.BurnRows.strip_local_row
#print axioms ThermoBlowup.BurnRows.strip_delta_local_bound
#print axioms ThermoBlowup.BurnRows.transition_cold_robin_and_decay
#print axioms ThermoBlowup.BurnRows.trans_frameQ_master
#print axioms ThermoBlowup.BurnRows.trans_conjRep_frame_bound
#print axioms ThermoBlowup.BurnRows.burntransitionv4_scalar_family
-- SpecChain6 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.trans_column_family
#print axioms ThermoBlowup.SpecChain.sector_column_family
#print axioms ThermoBlowup.SpecChain.interresv4_theorem_family
-- InnerCountA1 (Helper B, round 10, Track I: the analytic inner count)
#print axioms ThermoBlowup.InnerCount.inner_d2Op
#print axioms ThermoBlowup.InnerCount.inner_self_d2Op
#print axioms ThermoBlowup.InnerCount.freeG_mem_H2_and_right
#print axioms ThermoBlowup.InnerCount.GRes_isResolventOn
#print axioms ThermoBlowup.InnerCount.GRes_differentiableOn
#print axioms ThermoBlowup.InnerCount.d2SubQ_coercive
#print axioms ThermoBlowup.InnerCount.hasD2SubQRightInv_slitPlane
#print axioms ThermoBlowup.InnerCount.RRes_isResolventOn
#print axioms ThermoBlowup.InnerCount.RRes_differentiableOn
#print axioms ThermoBlowup.InnerCount.RRes_eq_GRes_sub
-- InnerCountA2 (Helper B, round 10, Track I: the analytic inner count)
#print axioms ThermoBlowup.InnerCount.kerOp_compact_of_continuous_complex
#print axioms ThermoBlowup.InnerCount.kerOpLp_isHS_and_hsNorm_le
#print axioms ThermoBlowup.InnerCount.wMult_comp_GRes_compact
#print axioms ThermoBlowup.InnerCount.wMult_comp_RRes_compact
#print axioms ThermoBlowup.InnerCount.S_raw_Omega_compact
#print axioms ThermoBlowup.InnerCount.S_raw_compact
#print axioms ThermoBlowup.InnerCount.S_raw_Omega_differentiableOn
#print axioms ThermoBlowup.InnerCount.S_raw_differentiableOn
#print axioms ThermoBlowup.InnerCount.S_raw_Omega_continuousOn
#print axioms ThermoBlowup.InnerCount.isInnerEigenvalue_iff_not_isUnit_S_raw_Omega
#print axioms ThermoBlowup.InnerCount.isInnerEigenvalue_iff_not_isUnit_S_raw
#print axioms ThermoBlowup.InnerCount.isOpen_slitPlane_inter_nonEig
#print axioms ThermoBlowup.InnerCount.innerResD_differentiableOn
#print axioms ThermoBlowup.InnerCount.innerResA_differentiableOn
#print axioms ThermoBlowup.InnerCount.innerResB_differentiableOn
#print axioms ThermoBlowup.InnerCount.innerRes_isResolventOn
#print axioms ThermoBlowup.InnerCount.innerRes_differentiableOn
-- InnerCountA3 (Helper B, round 10, Track I: the analytic inner count)
#print axioms ThermoBlowup.InnerCount.uVec_le_exp_neg_third
#print axioms ThermoBlowup.InnerCount.ode_unique_on_univ
#print axioms ThermoBlowup.InnerCount.cmpU_spec
-- SpecChain7 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.innerSin_eq_S_raw_Omega
#print axioms ThermoBlowup.SpecChain.weighted_ibp_d2Op
#print axioms ThermoBlowup.SpecChain.weighted_d2_energy
#print axioms ThermoBlowup.SpecChain.model_weighted_bounds
#print axioms ThermoBlowup.SpecChain.cutoff_pullback_ouDomain
#print axioms ThermoBlowup.SpecChain.schur_eq_normalized
#print axioms ThermoBlowup.SpecChain.local_bracket_approx
-- InnerCountA4 (Helper B, round 10, Track I: the analytic inner count)
#print axioms ThermoBlowup.InnerCount.rightFwdU_spec
#print axioms ThermoBlowup.InnerCount.backU_spec
-- InnerCountA5 (Helper B, round 10, Track I: the analytic inner count)
#print axioms ThermoBlowup.InnerCount.uMinusH_spec
#print axioms ThermoBlowup.InnerCount.uPlusH_spec
#print axioms ThermoBlowup.InnerCount.uMinusH_zero
#print axioms ThermoBlowup.InnerCount.uPlusH_zero
#print axioms ThermoBlowup.InnerCount.wronskH_zero
#print axioms ThermoBlowup.InnerCount.exists_RKer_bounds
#print axioms ThermoBlowup.InnerCount.RRes_sq_apply_compact
#print axioms ThermoBlowup.InnerCount.RRes_sq_wMult_ae
-- InnerCountA6 (Helper B, round 10, Track I: the analytic inner count)
#print axioms ThermoBlowup.InnerCount.hasFDerivAt_L2R2_of_separately_holomorphic
#print axioms ThermoBlowup.InnerCount.exists_CKer_bound
#print axioms ThermoBlowup.InnerCount.CKer_eq_conv
#print axioms ThermoBlowup.InnerCount.exists_SKer_bound
#print axioms ThermoBlowup.InnerCount.S_ext_compact
#print axioms ThermoBlowup.InnerCount.S_ext_isHS_and_hsNorm_le
#print axioms ThermoBlowup.InnerCount.SKerLp_hasFDerivAt
#print axioms ThermoBlowup.InnerCount.SKerLp_differentiableOn
#print axioms ThermoBlowup.InnerCount.S_ext_differentiableOn
#print axioms ThermoBlowup.InnerCount.S_ext_conjL2
#print axioms ThermoBlowup.InnerCount.S_ext_eq_S_raw
#print axioms ThermoBlowup.InnerCount.S_ext_zero_k
#print axioms ThermoBlowup.InnerCount.deriv_RKer_zero
#print axioms ThermoBlowup.InnerCount.hasDerivAt_S_ext_zero
#print axioms ThermoBlowup.InnerCount.innercountv4_analytic
-- SpecChain8 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.innerfinitev4_theorem_family
#print axioms ThermoBlowup.SpecChain.differentiableOn_innerSin
#print axioms ThermoBlowup.SpecChain.continuousOn_innerSin
#print axioms ThermoBlowup.SpecChain.isUnit_innerSin_near_zero
#print axioms ThermoBlowup.SpecChain.innerfinitev4_intermediate_family
#print axioms ThermoBlowup.SpecChain.innerfinitev4_contours_compact_family
#print axioms ThermoBlowup.SpecChain.innerfinitev4_contours_exterior_family
-- InnerCountA7 (Helper B, round 10, Track I: the analytic inner count)
#print axioms ThermoBlowup.InnerCount.exists_schur_polydisc
#print axioms ThermoBlowup.InnerCount.f_schur_taylor_at_center
#print axioms ThermoBlowup.InnerCount.exists_local_simple_root
#print axioms ThermoBlowup.InnerCount.algebraic_simplicity_at_root
#print axioms ThermoBlowup.InnerCount.eigenvalue_norm_lt_two
#print axioms ThermoBlowup.InnerCount.scalar_form_nonneg_H2
#print axioms ThermoBlowup.InnerCount.no_eigenvalue_L1_slitPlane
#print axioms ThermoBlowup.InnerCount.exists_annulus_exclusion
#print axioms ThermoBlowup.InnerCount.no_eigenvalue_zero
#print axioms ThermoBlowup.InnerCount.innercountv4_theorem
-- SpecChain9 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.fast_ordinary_resolvent_wide
#print axioms ThermoBlowup.SpecChain.fasttransferv4_ordinary_family
#print axioms ThermoBlowup.SpecChain.inner_fast_limiting_data
#print axioms ThermoBlowup.SpecChain.fasttransferv4_theorem_family
-- SpecChain10 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.reducedRes_holomorphic_and_derivs
#print axioms ThermoBlowup.SpecChain.frozenallv4_five_family
#print axioms ThermoBlowup.SpecChain.frozenallv4_strip_family
#print axioms ThermoBlowup.SpecChain.frozenallv4_kernel_family
-- BurnRows5c (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.m3_frameKernel_bounds_compact
#print axioms ThermoBlowup.BurnRows.physGamma_hermite_compact
#print axioms ThermoBlowup.BurnRows.frameKernel_hermite_compact
#print axioms ThermoBlowup.BurnRows.frameB_identity_compact
#print axioms ThermoBlowup.BurnRows.burncompact_frame_local_at
#print axioms ThermoBlowup.BurnRows.compact_fuel_energy_at
#print axioms ThermoBlowup.BurnRows.burncompact_window_diag_at
#print axioms ThermoBlowup.BurnRows.burncompact_renergy_at
#print axioms ThermoBlowup.BurnRows.burncompact_local_at
#print axioms ThermoBlowup.BurnRows.burncompact_elim_at
#print axioms ThermoBlowup.BurnRows.rieszP_eq_of_no_eigenvalues_annulus
#print axioms ThermoBlowup.BurnRows.cauchyRes_cauchy_deriv_bounds
#print axioms ThermoBlowup.BurnRows.cauchyRes_filtered_cauchy_deriv_bounds
-- BurnRows5 (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.burncompact_cauchy_at
#print axioms ThermoBlowup.BurnRows.burncompact_annulus_family
#print axioms ThermoBlowup.BurnRows.burncompactv4_rows_family
-- BurnRows5b (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.burntransitionv4_rows_family
-- BurnRows6a1 (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.ode_l2_interval_bootstrap
#print axioms ThermoBlowup.BurnRows.hot_cutoff_energy_real
#print axioms ThermoBlowup.BurnRows.cutoff_energy_sector
#print axioms ThermoBlowup.BurnRows.preinter_step2_sector
#print axioms ThermoBlowup.BurnRows.hot_adj_conjRep_bound
#print axioms ThermoBlowup.BurnRows.frame_extended_on_Icc
#print axioms ThermoBlowup.BurnRows.sector_ambient_col_at
-- BurnRows6a2 (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.prepared_elim_eq_sector
#print axioms ThermoBlowup.BurnRows.preinter_v0_and_h_at
#print axioms ThermoBlowup.BurnRows.preinterv4_ambient_family
#print axioms ThermoBlowup.BurnRows.pre_pin_core_point
#print axioms ThermoBlowup.BurnRows.pre_pin_profile_family
-- BurnRows6a3 (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.cauchyRes_pinProj_out_bounds
#print axioms ThermoBlowup.BurnRows.preinterv4_unproj_family
#print axioms ThermoBlowup.BurnRows.preinterv4_pin_family
#print axioms ThermoBlowup.BurnRows.preinterv4_sector_family
-- BurnRows6a (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.trans_core_and_adj_amp_at
#print axioms ThermoBlowup.BurnRows.preinterv4_transition_family
-- BurnRows6b (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.upperbridgev4_comparison_family
#print axioms ThermoBlowup.BurnRows.fast_ordinary_resolvent_sector
#print axioms ThermoBlowup.BurnRows.upperbridgev4_inverse_family
#print axioms ThermoBlowup.BurnRows.upperbridge_real_form_at
#print axioms ThermoBlowup.BurnRows.upperbridgev4_rows_family
-- BurnRows6c (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.precompactv4_rows_family
#print axioms ThermoBlowup.BurnRows.highv4_filtered_family
-- BurnRows6 (Helper B, round 10, Track B: burning and prepared source rows, frozen filtered kernels)
#print axioms ThermoBlowup.BurnRows.filteredkernelv4_theorem_family
-- CentralSp1 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.formNormSq_apply_of_tsum_basis
#print axioms ThermoBlowup.CentralSp.hasDerivAt_ouRep_frameBreg
#print axioms ThermoBlowup.CentralSp.norm_ouRep_frameBreg_le_sphere
#print axioms ThermoBlowup.CentralSp.physGamma_hermFun_integral
#print axioms ThermoBlowup.CentralSp.frameKernel_hermFun_integral
#print axioms ThermoBlowup.CentralSp.frameKernel_weighted_sq_integrable
#print axioms ThermoBlowup.CentralSp.frameKernel_tail_sq_bound
#print axioms ThermoBlowup.CentralSp.frameB_kummer_identity
-- CentralSp2 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.cold_sup_of_cut_source
#print axioms ThermoBlowup.CentralSp.frameBreg_split_local_bound
#print axioms ThermoBlowup.CentralSp.formNormSq_freeResolvent_le_two_div_a
#print axioms ThermoBlowup.CentralSp.ouRep_freeResolvent_local_le
#print axioms ThermoBlowup.CentralSp.scalar_local_and_form_bounds
#print axioms ThermoBlowup.CentralSp.elimSol_local_and_form_bounds
-- CentralSp3 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.ouRep_rieszP_le
#print axioms ThermoBlowup.CentralSp.rieszP_formNormSq_le
#print axioms ThermoBlowup.CentralSp.coupled_eig_deriv_strip_bound
#print axioms ThermoBlowup.CentralSp.exists_real_unit_eigen
#print axioms ThermoBlowup.CentralSp.elimH_circle_bound
-- CentralSp4 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.pocket_columns_local_at
#print axioms ThermoBlowup.CentralSp.pocket_resolvent_local_and_form_at
-- CentralSp5 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.pocket_annulus_point_bundle
#print axioms ThermoBlowup.CentralSp.centralspacev4_pocket_annulus_family
#print axioms ThermoBlowup.CentralSp.centralspacev4_local_family
-- CentralSp6 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.gw_poly_tail_le
#print axioms ThermoBlowup.CentralSp.zero_flux_repr_of_ode
#print axioms ThermoBlowup.CentralSp.hot_boundary_decay_at
#print axioms ThermoBlowup.CentralSp.hot_coop_comparison_at
#print axioms ThermoBlowup.CentralSp.hot_derivs_and_moments_at
#print axioms ThermoBlowup.CentralSp.centralspacev4_hot_column_at
#print axioms ThermoBlowup.CentralSp.centralspacev4_hot_family
-- CentralSp7 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.cold_fuel_variation_at
#print axioms ThermoBlowup.CentralSp.temp_tv_at
#print axioms ThermoBlowup.CentralSp.amp_drift_pairing_at
#print axioms ThermoBlowup.CentralSp.centralspacev4_variation_family
#print axioms ThermoBlowup.CentralSp.centralspacev4_dilationnorm_family
#print axioms ThermoBlowup.CentralSp.centralspacev4_ampdrift_family
-- CentralSp8 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.inner_d_star_and_profile_at
#print axioms ThermoBlowup.CentralSp.refCol_nice_and_pin_at
#print axioms ThermoBlowup.CentralSp.refCol_strip_approx_at
#print axioms ThermoBlowup.CentralSp.scale_align_Ps_Pan_at
#print axioms ThermoBlowup.CentralSp.centralpin_strip_approx_at
#print axioms ThermoBlowup.CentralSp.centralpin_from_strip_at
#print axioms ThermoBlowup.CentralSp.centralpinv4_theorem_family
-- ProfileC1_2 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.IsC1LipAt.taylor_remainder
#print axioms ThermoBlowup.ProfileC1.IsC1LipAt.implicitFunction
#print axioms ThermoBlowup.ProfileC1.IsC1LipAt.fixedPoint
#print axioms ThermoBlowup.ProfileC1.isC1LipAt_bcf_of_segment_deriv
-- ProfileC1_3 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.WDeriv.to_bcf_isC1LipAt
#print axioms ThermoBlowup.ProfileC1.isC1LipAt_back_integral
#print axioms ThermoBlowup.ProfileC1.isC1LipAt_gauss_integral
-- ProfileC1_4 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.contDiffOn_Pstar
#print axioms ThermoBlowup.ProfileC1.hotCoeffWDeriv_of_adm
#print axioms ThermoBlowup.ProfileC1.isC1LipAt_hotRhoRMap
#print axioms ThermoBlowup.ProfileC1.isC1LipAt_hotSMap
#print axioms ThermoBlowup.ProfileC1.exists_hotSigmaFix_isC1LipAt
-- ProfileC1_5 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.isC1LipAt_hotTMap
#print axioms ThermoBlowup.ProfileC1.exists_hotOmegaFix_isC1LipAt
#print axioms ThermoBlowup.ProfileC1.hotregv4_Frechet
-- ProfileC1_6 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.hotCan_local_C1
#print axioms ThermoBlowup.ProfileC1.hotCan_contDiffOn
#print axioms ThermoBlowup.ProfileC1.hotCan_fderiv_bounds_int
#print axioms ThermoBlowup.ProfileC1.hotCan_local_C1_with_bounds
#print axioms ThermoBlowup.ProfileC1.hotv3_construction
-- ProfileC1_1 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.contDiff_kummerK_sin
#print axioms ThermoBlowup.ProfileC1.contDiff_kummerK
#print axioms ThermoBlowup.ProfileC1.coldSol_kummerK
#print axioms ThermoBlowup.ProfileC1.contDiff_kummerK'
#print axioms ThermoBlowup.ProfileC1.coldFamily_eq_kummerK
#print axioms ThermoBlowup.ProfileC1.coldFamily_eq_kummerK'
#print axioms ThermoBlowup.ProfileC1.contDiffAt_K_joint
#print axioms ThermoBlowup.ProfileC1.contDiffAt_K'_joint
#print axioms ThermoBlowup.ProfileC1.contDiffAt_firstZero
#print axioms ThermoBlowup.ProfileC1.contDiffOn_firstZero_Ioi
#print axioms ThermoBlowup.ProfileC1.contDiffOn_firstZero
#print axioms ThermoBlowup.ProfileC1.continuousWithinAt_sigmaOf
#print axioms ThermoBlowup.ProfileC1.contDiffOn_sigmaOf
#print axioms ThermoBlowup.ProfileC1.hasDerivWithinAt_sigmaOf
#print axioms ThermoBlowup.ProfileC1.shape_log_ge_one
#print axioms ThermoBlowup.ProfileC1.coldv3_firstzero
-- ProfileC1_7 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.ode_flow_contDiffOn
#print axioms ThermoBlowup.ProfileC1.coldODE_contDiffOn
#print axioms ThermoBlowup.ProfileC1.coldregv3_inputs
#print axioms ThermoBlowup.ProfileC1.coldCanPB_contDiffOn
#print axioms ThermoBlowup.ProfileC1.coldCan_all_contDiffOn
#print axioms ThermoBlowup.ProfileC1.coldregv3_theorem
-- ProfileC1_8 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.zoneODE_contDiffOn
#print axioms ThermoBlowup.ProfileC1.zoneFlow_local_C1
#print axioms ThermoBlowup.ProfileC1.zoneSol_contDiffOn
#print axioms ThermoBlowup.ProfileC1.zonev3_C1_abstract
#print axioms ThermoBlowup.ProfileC1.zoneAt_local_C1
#print axioms ThermoBlowup.ProfileC1.zoneAt_contDiffOn
#print axioms ThermoBlowup.ProfileC1.zoneAt_fderiv_bounds_int
#print axioms ThermoBlowup.ProfileC1.zoneAt_local_C1_with_bounds
#print axioms ThermoBlowup.ProfileC1.zonev3_C1
-- ProfileC1_9 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.hotRegionSol_strict_class
#print axioms ThermoBlowup.ProfileC1.assembled_profileF
#print axioms ThermoBlowup.ProfileC1.cut_locally_constant
#print axioms ThermoBlowup.ProfileC1.cutv3_overlap
-- ProfileC1_10 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.zMid_local_C1
#print axioms ThermoBlowup.ProfileC1.matchDataF_box_local_C1
#print axioms ThermoBlowup.ProfileC1.matchDataF_Gt_contDiffAt
#print axioms ThermoBlowup.ProfileC1.matchDataF_box_contDiffOn
#print axioms ThermoBlowup.ProfileC1.cutv3_explicit_beta
#print axioms ThermoBlowup.ProfileC1.inputv3_all_premises
-- ProfileC1_11 (Helper B, round 10, Track P: Part I parameter regularity)
#print axioms ThermoBlowup.ProfileC1.physFlow_local_C1
#print axioms ThermoBlowup.ProfileC1.local_C1_branch_at
#print axioms ThermoBlowup.ProfileC1.refProfile_Icc_contDiffAt
#print axioms ThermoBlowup.ProfileC1.cutv3_global_C1
#print axioms ThermoBlowup.ProfileC1.contDiffOn_bcf_Ici_of_compact_and_tail
#print axioms ThermoBlowup.ProfileC1.assemblev3_step8_Linfty_C1
#print axioms ThermoBlowup.ProfileC1.assemblev3_theorem
-- CentralSp9a (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.dot_continuousOn_family
#print axioms ThermoBlowup.CentralSp.centralenvv4_forcing_column_at
-- CentralSp9 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.centralenvv4_forcing_family
-- CentralSp10 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.centralenvv4_hot_family
-- CentralSp11a (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.centralenvv4_spatial_family
-- Wave2_W1 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.row_psi_volterra
#print axioms ThermoBlowup.Wave2.row_v_volterra
#print axioms ThermoBlowup.Wave2.weakdriftv4_cold_core
#print axioms ThermoBlowup.Wave2.weakdriftv4_hot_core
#print axioms ThermoBlowup.Wave2.weakdriftv4_density_of_row
#print axioms ThermoBlowup.Wave2.weakdriftv4_density_family
-- Wave2_W6 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.weakdriftv4_pairing_at
#print axioms ThermoBlowup.Wave2.weakdriftv4_pairings_family
#print axioms ThermoBlowup.Wave2.reactionDerivFactor_eq_expanded
#print axioms ThermoBlowup.Wave2.ref_param_derivs_continuousOn
#print axioms ThermoBlowup.Wave2.ampparamv4_reaction_at
#print axioms ThermoBlowup.Wave2.ampparamv4_reaction_family
-- Wave2_W7 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.leftPertInt_C1
#print axioms ThermoBlowup.Wave2.classical_eigen_mem_fixedDomain
-- CentralSp12a (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.centralgraphv4_left_family
-- CentralSp11 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.centralenvv4_prepared_family
-- Wave2_W8 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.ampparamv4_domain_family
#print axioms ThermoBlowup.Wave2.ampparamv4_lambda_family
-- Wave2_W4 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.core_row_hasDerivAt_complex
#print axioms ThermoBlowup.Wave2.core_row_continuousAt_deriv
#print axioms ThermoBlowup.Wave2.rescale_connection_complex
#print axioms ThermoBlowup.Wave2.chi_memLp_of_poly_tail
#print axioms ThermoBlowup.Wave2.chi_eigenrow_on_fixedDomain
#print axioms ThermoBlowup.Wave2.ampRow_eq_core_row
#print axioms ThermoBlowup.Wave2.moving_weight_pointwise_deriv
#print axioms ThermoBlowup.Wave2.ampRow_moving_weight_deriv
#print axioms ThermoBlowup.Wave2.central_eigenvalue_gap_family
#print axioms ThermoBlowup.Wave2.weak_connection_identity
#print axioms ThermoBlowup.Wave2.one_connection_bound_complex
#print axioms ThermoBlowup.Wave2.ampparamv4_functional_family
-- Wave2_W9 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.ampdiagv4_weaknumerator_family
#print axioms ThermoBlowup.Wave2.ampdiagv4_column_family
-- Wave2_W10 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.ampdiagv4_cold_family
#print axioms ThermoBlowup.Wave2.ampdiagv4_theorem_family
-- CentralSp12 (Helper B, round 10, Track C: central columns)
#print axioms ThermoBlowup.CentralSp.centralgraphv4_projections_family
#print axioms ThermoBlowup.CentralSp.centralgraphv4_rows_family
-- DynStmt1 (Helper B, round 10, Track D: Parts V–VII statement layer and reduction)
#print axioms ThermoBlowup.Dyn.canonColdFamily
-- DynStmt5 (Helper B, round 10, Track D: Parts V–VII statement layer and reduction)
#print axioms ThermoBlowup.Dyn.blowupFramework_of_statements
#print axioms ThermoBlowup.Dyn.paperResults_of_statements
#print axioms ThermoBlowup.Dyn.theoremA_of_statements
#print axioms ThermoBlowup.Dyn.evo_vanishing_of_theoremA
-- DynStmt7 (Helper B, round 10, Track D: Parts V–VII statement layer and reduction)
#print axioms ThermoBlowup.Dyn.rc9_physical_proved
#print axioms ThermoBlowup.Dyn.paperResults_of_partVII
#print axioms ThermoBlowup.Dyn.theoremA_of_partVII
#print axioms ThermoBlowup.Dyn.evo_vanishing_of_partVII
#print axioms ThermoBlowup.Dyn.sharpness_of_partVII
#print axioms ThermoBlowup.Dyn.fimiv7_allpairinterface_A_bounds_proved
#print axioms ThermoBlowup.Dyn.fimiv7_allpairinterface_split_proved
#print axioms ThermoBlowup.Dyn.fimiv7_rawvector_eps_eq
#print axioms ThermoBlowup.Dyn.fimiv7_rawvector_modal_proved
#print axioms ThermoBlowup.Dyn.fimiv7_phase_cVel_eq
#print axioms ThermoBlowup.Dyn.fimiv7_phase_hs_proved
#print axioms ThermoBlowup.Dyn.filteredprepv6_compatibility_algebra_proved
#print axioms ThermoBlowup.Dyn.fimiv7_P32_profiles_of_snapshot
#print axioms ThermoBlowup.Dyn.hotflatv5_profile_of_snapshot
#print axioms ThermoBlowup.Dyn.uc8_laplace_of_snapshot
#print axioms ThermoBlowup.Dyn.rc9_chart_dae_of_snapshot
#print axioms ThermoBlowup.Dyn.evo_origin_root_of_snapshot
#print axioms ThermoBlowup.Dyn.evo_terminal_closing_of_snapshot
-- SpecChain1 (Helper B, round 10, Track S: the spectral chain (transv4 … frozenallv4))
#print axioms ThermoBlowup.SpecChain.cOut_differentiableAt_trans
#print axioms ThermoBlowup.SpecChain.transv4_derivatives_family
-- Wave2_K1 (Helper B, round 10, Track K: frozen kernels along paths (abstract forms))
#print axioms ThermoBlowup.Wave2.causalFilter_hasDerivAt
#print axioms ThermoBlowup.Wave2.pairKernel_conv_eq
#print axioms ThermoBlowup.Wave2.pairTVMeasure_moment
#print axioms ThermoBlowup.Wave2.pairmeasurev4_abstract
#print axioms ThermoBlowup.Wave2.refCol_family_props
#print axioms ThermoBlowup.Wave2.pairmeasurev4_family
#print axioms ThermoBlowup.Wave2.bounded_extension_of_adjoint_graph
#print axioms ThermoBlowup.Wave2.hasDerivAt_of_resolvent_id
#print axioms ThermoBlowup.Wave2.iteratedDeriv_multiplier_eq
#print axioms ThermoBlowup.Wave2.driftkernelv4_multiplier
#print axioms ThermoBlowup.Wave2.driftkernelv4_theorem
#print axioms ThermoBlowup.Wave2.driftkernelv4_commutator
#print axioms ThermoBlowup.Wave2.driftkernelv4_commutator_weighted
#print axioms ThermoBlowup.Wave2.driftkernelv4_commutator_of_theorem
-- Wave2_K2 (Helper B, round 10, Track K: frozen kernels along paths (abstract forms))
#print axioms ThermoBlowup.Wave2.coupledOp_diff_factorization
#print axioms ThermoBlowup.Wave2.mixedreactv4_multiplier_bounds
#print axioms ThermoBlowup.Wave2.mixedreactv4_bounded
-- Wave2_K3 (Helper B, round 10, Track K: frozen kernels along paths (abstract forms))
#print axioms ThermoBlowup.Wave2.mixedsourcev4_ratio_four_family
#print axioms ThermoBlowup.Wave2.mixedsourcev4_local_pin_family
#print axioms ThermoBlowup.Wave2.mixedsourcev4_source_transfer
#print axioms ThermoBlowup.Wave2.mixedsourcev4_theorem
#print axioms ThermoBlowup.Wave2.mixedsourcev4_unnormalized
-- Wave2_K4 (Helper B, round 10, Track K: frozen kernels along paths (abstract forms))
#print axioms ThermoBlowup.Wave2.artificialv4_impulse
#print axioms ThermoBlowup.Wave2.causal_exp_conv_moments
#print axioms ThermoBlowup.Wave2.causal_exp_conv_pointwise
#print axioms ThermoBlowup.Wave2.artificialv4_fullkernel
-- Wave2_K5 (Helper B, round 10, Track K: frozen kernels along paths (abstract forms))
#print axioms ThermoBlowup.Wave2.ordinarykernelv4_trace
#print axioms ThermoBlowup.Wave2.scalar_filter_deriv_bounds
#print axioms ThermoBlowup.Wave2.ordinarykernelv4_bands
#print axioms ThermoBlowup.Wave2.dyadic_three_quarter_inversion
#print axioms ThermoBlowup.Wave2.dyadic_half_inversion
#print axioms ThermoBlowup.Wave2.ordinarykernelv4_theorem
#print axioms ThermoBlowup.Wave2.ordinarykernelv4_field
#print axioms ThermoBlowup.Wave2.ambientkernelv4_theorem
-- Wave2_K6 (Helper B, round 10, Track K: frozen kernels along paths (abstract forms))
#print axioms ThermoBlowup.Wave2.mixedsourcev4_Mkernel
#print axioms ThermoBlowup.Wave2.mixedsourcev4_Mkernel_components
#print axioms ThermoBlowup.Wave2.mixedreactv4_cold_hot_deriv_bounds
#print axioms ThermoBlowup.Wave2.mixedreactv4_theorem
#print axioms ThermoBlowup.Wave2.depthobsv4_kernel_transfer
#print axioms ThermoBlowup.Wave2.depthobsv4_filtered
#print axioms ThermoBlowup.Wave2.allpairv4_time_gap
#print axioms ThermoBlowup.Wave2.allpairv4_absorption
#print axioms ThermoBlowup.Wave2.allpairv4_monomial_abstract
#print axioms ThermoBlowup.Wave2.allpairv4_monomial_family
#print axioms ThermoBlowup.Wave2.allpairv4_theorem
#print axioms ThermoBlowup.Wave2.allpairv4_unnormalized
#print axioms ThermoBlowup.Wave2.modalpairv4_nearvelocity
#print axioms ThermoBlowup.Wave2.modalpairv4_theorem
-- Wave2_K7 (Helper B, round 10, Track K: frozen kernels along paths (abstract forms))
#print axioms ThermoBlowup.Wave2.outerrowsv4_C1_tail_bounded
#print axioms ThermoBlowup.Wave2.outerrowsv4_C1
#print axioms ThermoBlowup.Wave2.outerrowsv4_static
#print axioms ThermoBlowup.Wave2.outerrowsv4_derivative
#print axioms ThermoBlowup.Wave2.outerdiagv4_inverse
#print axioms ThermoBlowup.Wave2.outerdiagv4_physical_tail
#print axioms ThermoBlowup.Wave2.outerdiagv4_moments
#print axioms ThermoBlowup.Wave2.outerdiagv4_theorem
#print axioms ThermoBlowup.Wave2.outerdiagv4_fullrows
-- Wave2_W11 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.central_left_and_offdiag_family
#print axioms ThermoBlowup.Wave2.central_proj_deriv_family
-- Wave2_W12 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.weakgaugev4_theorem_family
-- Wave2_W2 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.pinmodesv4_F0_family
#print axioms ThermoBlowup.Wave2.pinmodesv4_F0_C1_of_deriv_cont
#print axioms ThermoBlowup.Wave2.pinNormDenom_hasDerivAt_family
#print axioms ThermoBlowup.Wave2.pinparamv4_row_family
#print axioms ThermoBlowup.Wave2.pinparamv4_row_C1_of_deriv_cont
-- Wave2_W3 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.gram_pairing_fin2_real
#print axioms ThermoBlowup.Wave2.gram_pairing_fin2_complex
#print axioms ThermoBlowup.Wave2.pinmodesv4_gram_abstract
#print axioms ThermoBlowup.Wave2.famPoly_mul_mu_tendsto_zero
#print axioms ThermoBlowup.Wave2.pinmodesv4_gram_family
#print axioms ThermoBlowup.Wave2.coupled_resolvent_reconstruct
#print axioms ThermoBlowup.Wave2.ouRep_circleIntegral_comm
#print axioms ThermoBlowup.Wave2.pinmodesv4_ordinary_family
-- Wave2_W5 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.low_green_solution_inhom
#print axioms ThermoBlowup.Wave2.wronskian_cold_inhom
#print axioms ThermoBlowup.Wave2.cold_robin_inhom_bound
#print axioms ThermoBlowup.Wave2.fuel_hot_tail_comparison
#print axioms ThermoBlowup.Wave2.driftsourcev4_fuel_family
-- Wave2_W13 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.pinmodesv4_ordinary_unconditional_family
#print axioms ThermoBlowup.Wave2.driftsourcev4_physGamma_bounds
#print axioms ThermoBlowup.Wave2.ouRep_thermal_eq_physGamma
#print axioms ThermoBlowup.Wave2.driftsourcev4_theorem_family
-- Wave2_W14 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.pinmodesv4_F0_C1_family
#print axioms ThermoBlowup.Wave2.pinparamv4_row_C1_family
#print axioms ThermoBlowup.Wave2.pinmodesv4_theorem_family
#print axioms ThermoBlowup.Wave2.pinmodesv4_b_family
#print axioms ThermoBlowup.Wave2.pinmodesv4_gram_actual_family
#print axioms ThermoBlowup.Wave2.pinmodesv4_sigma_family
-- Wave2_W15 (Helper B, round 10, Track W: physical parameter derivatives, drift sources, pin modes)
#print axioms ThermoBlowup.Wave2.geompairv4_theorem_family
-- DynColdDepth: Theorem coldtrajv5:depth and Lemma coldtrajv5:raw for the chart of the physical solution
#print axioms ThermoBlowup.DynCold.posPoly_eval_le
#print axioms ThermoBlowup.DynCold.posPoly_sum_nonneg
#print axioms ThermoBlowup.DynCold.exists_posPoly_ge
#print axioms ThermoBlowup.DynCold.theta_facts
#print axioms ThermoBlowup.DynCold.chart_derivs
#print axioms ThermoBlowup.DynCold.profW_eq
#print axioms ThermoBlowup.DynCold.profF_eq
#print axioms ThermoBlowup.DynCold.range_refW
#print axioms ThermoBlowup.DynCold.refDepth_eq
#print axioms ThermoBlowup.DynCold.fullFuel_eq
#print axioms ThermoBlowup.DynCold.raw_equations_full
#print axioms ThermoBlowup.DynCold.raw_equations
#print axioms ThermoBlowup.DynCold.raw_v_equation
#print axioms ThermoBlowup.DynCold.beta_mono
#print axioms ThermoBlowup.DynCold.tau_pos
#print axioms ThermoBlowup.DynCold.cutPoint_eq_coldZeta
#print axioms ThermoBlowup.DynCold.exp_lawQB
#print axioms ThermoBlowup.DynCold.coldtrajv5_depth_chart_of_continuousOn
#print axioms ThermoBlowup.DynCold.refW_lipschitz_param
#print axioms ThermoBlowup.DynCold.refW_joint_continuousOn
#print axioms ThermoBlowup.DynCold.rawZv_continuousOn
#print axioms ThermoBlowup.DynCold.coldtrajv5_depth_chart
#print axioms ThermoBlowup.DynCold.fullFuel_cap
#print axioms ThermoBlowup.DynCold.coldtrajv5_depth_chart_physical
-- DynCutIdentity: Lemma cutresv6:identity (the exact localized equation) for the chart of the physical solution
#print axioms ThermoBlowup.DynCold.profF'_eq
#print axioms ThermoBlowup.DynCold.profW'_eq
#print axioms ThermoBlowup.DynCold.ext_profile_ode
#print axioms ThermoBlowup.DynCold.ode_third
#print axioms ThermoBlowup.DynCold.profile_derivs
#print axioms ThermoBlowup.DynCold.dilation_column_derivs
#print axioms ThermoBlowup.DynCold.refFa_param_differentiable
#print axioms ThermoBlowup.DynCold.cutoff_derivs
#print axioms ThermoBlowup.DynCold.aug_space_core
#print axioms ThermoBlowup.DynCold.aug_space_derivs
#print axioms ThermoBlowup.DynCold.aug_time_deriv
#print axioms ThermoBlowup.DynCold.cut_algebra_u
#print axioms ThermoBlowup.DynCold.cut_algebra_v
#print axioms ThermoBlowup.DynCold.cutResU_sub
#print axioms ThermoBlowup.DynCold.cutResV_sub
#print axioms ThermoBlowup.DynCold.sourceGUc_u_eq
#print axioms ThermoBlowup.DynCold.sourceGUc_v_eq
#print axioms ThermoBlowup.DynCold.rawExp_eq_exp_lawQB
#print axioms ThermoBlowup.DynCold.cutresv6_identity_chart
#print axioms ThermoBlowup.DynCold.cutresv6_identity_regular
#print axioms ThermoBlowup.DynCold.nonlin_split_u
#print axioms ThermoBlowup.DynCold.nonlin_split_v
#print axioms ThermoBlowup.DynCold.nonlinExpU_eq
#print axioms ThermoBlowup.DynCold.nonlinExpV_eq
#print axioms ThermoBlowup.DynCold.yh_eq
#print axioms ThermoBlowup.DynCold.cutresv6_identity_paper
-- DynScalarCut: Lemma coldtrajv5:scalarcut, equation (coldtrajv5:refvalid), for the constructed family
#print axioms ThermoBlowup.DynCold.coldtrajv5_scalarcut_holds
-- DynHotFlat: Lemma hotflatv5:reference for the constructed family and the chart
#print axioms ThermoBlowup.DynCold.poly_rpow_small
#print axioms ThermoBlowup.DynCold.posPoly_prod_small
#print axioms ThermoBlowup.DynCold.eighty_log_le
#print axioms ThermoBlowup.DynCold.two_calWdot_le
#print axioms ThermoBlowup.DynCold.chartB_ge_seven
#print axioms ThermoBlowup.DynCold.hot_flat_static
#print axioms ThermoBlowup.DynCold.clock_derivs
#print axioms ThermoBlowup.DynCold.delta_deriv_bound
#print axioms ThermoBlowup.DynCold.cut_deriv_bound
#print axioms ThermoBlowup.DynCold.hotflatv5_reference_chart
#print axioms ThermoBlowup.DynCold.hotflatv5_reference_interval
-- DynChartGlue: IsChartTrajOn trajectories of the maximal solution satisfy ChartCtx
#print axioms ThermoBlowup.DynCold.chartCtx_of_isChartTrajOn
#print axioms ThermoBlowup.DynCold.ChartCtx.mono
-- PhysicalSmooth: the physical flow is smooth up to the initial time
#print axioms ThermoBlowup.Smooth.XReg.mul
#print axioms ThermoBlowup.Smooth.XReg.comp
#print axioms ThermoBlowup.Smooth.XReg.duhamel_gain
#print axioms ThermoBlowup.Smooth.xreg_solution
#print axioms ThermoBlowup.Smooth.integral_identity_of_hasDerivWithinAt
#print axioms ThermoBlowup.Smooth.hasDerivWithinAt_of_integral_identity
#print axioms ThermoBlowup.Smooth.time_deriv_dx
#print axioms ThermoBlowup.Smooth.TReg.mul
#print axioms ThermoBlowup.Smooth.TReg.comp
#print axioms ThermoBlowup.Smooth.TReg.dxT
#print axioms ThermoBlowup.Smooth.fuel_time_deriv
#print axioms ThermoBlowup.Smooth.temp_time_deriv
#print axioms ThermoBlowup.Smooth.treg_solution
#print axioms ThermoBlowup.Smooth.hasFDerivWithinAt_of_partials
#print axioms ThermoBlowup.Smooth.contDiffOn_of_partials
#print axioms ThermoBlowup.Smooth.contDiffOn_infty_of_partials
#print axioms ThermoBlowup.Smooth.iteratedFDerivWithin_bound_of_partials
#print axioms ThermoBlowup.Smooth.smooth_solution
-- PhysicalParam: Lemma rc9:physical in full
#print axioms ThermoBlowup.Smooth.stability_dSpace2_zero
#print axioms ThermoBlowup.Smooth.TReg.time_lipschitz
#print axioms ThermoBlowup.Smooth.unifContAt_of
#print axioms ThermoBlowup.Smooth.continuousOn_of_unifContAt
#print axioms ThermoBlowup.Smooth.JointCont.congr
#print axioms ThermoBlowup.Smooth.DataCont4.cont2
#print axioms ThermoBlowup.Smooth.param_unif
#print axioms ThermoBlowup.Smooth.pde_up_to_zero
#print axioms ThermoBlowup.Smooth.maxSol_param_smooth
#print axioms ThermoBlowup.Smooth.contDiff_infty_expPow
#print axioms ThermoBlowup.Smooth.CbSmooth.of_admissible
#print axioms ThermoBlowup.Smooth.rc9_physical_full
#print axioms ThermoBlowup.Smooth.rc9_physical_param
-- CouplingComparison: the comparison principle for differences of values
#print axioms ThermoBlowup.Coupling.hasDerivAt_nonpos_of_right_max
#print axioms ThermoBlowup.Coupling.second_deriv_nonpos
#print axioms ThermoBlowup.Coupling.coupling_comparison
-- ColdGradCoupling: Theorem coldgradv5:theorem, weighted supremum conclusion
#print axioms ThermoBlowup.Coupling.gP_hasDerivAt_param
#print axioms ThermoBlowup.Coupling.Jint_le
#print axioms ThermoBlowup.Coupling.JintD_le
#print axioms ThermoBlowup.Coupling.Jint_identity
#print axioms ThermoBlowup.Coupling.Jint_le_exp_four
#print axioms ThermoBlowup.Coupling.Lf_hasDerivAt
#print axioms ThermoBlowup.Coupling.Lf1_hasDerivAt
#print axioms ThermoBlowup.Coupling.log_profile_le
#print axioms ThermoBlowup.Coupling.Bar_hasDerivAt_h
#print axioms ThermoBlowup.Coupling.Bar_hasDerivAt_hh
#print axioms ThermoBlowup.Coupling.Bar_hasDerivAt_s
#print axioms ThermoBlowup.Coupling.Bar_continuousOn
#print axioms ThermoBlowup.Coupling.gauss_part_nonneg
#print axioms ThermoBlowup.Coupling.profile_core
#print axioms ThermoBlowup.Coupling.profile_part_ge
#print axioms ThermoBlowup.Coupling.logiG_hasDerivAt
#print axioms ThermoBlowup.Coupling.logiL_hasDerivAt
#print axioms ThermoBlowup.Coupling.logiL_le
#print axioms ThermoBlowup.Coupling.theta_bracket
#print axioms ThermoBlowup.Coupling.barrier_interior
#print axioms ThermoBlowup.Coupling.BarY_neg
#print axioms ThermoBlowup.Coupling.BarX_gt
#print axioms ThermoBlowup.Coupling.rateInt_hasDerivAt
#print axioms ThermoBlowup.Coupling.cgC_hasDerivAt
#print axioms ThermoBlowup.Coupling.cgTheta_hasDerivAt
#print axioms ThermoBlowup.Coupling.cgAlpha_hasDerivAt
#print axioms ThermoBlowup.Coupling.alpha_deriv_bound
#print axioms ThermoBlowup.Coupling.diff_le_of_deriv_le
#print axioms ThermoBlowup.Coupling.deriv_le_of_diff_le
#print axioms ThermoBlowup.Coupling.coldgrad_difference
#print axioms ThermoBlowup.Coupling.coldgrad_upper
#print axioms ThermoBlowup.Coupling.coldgrad_sup_core
#print axioms ThermoBlowup.Coupling.small_of_decay
#print axioms ThermoBlowup.Coupling.coldgradv5_sup
-- ColdGradFamily: Corollary coldgradv5:physical for the constructed family
#print axioms ThermoBlowup.mu_two_sided
#print axioms ThermoBlowup.cold_cut_inclusion
#print axioms ThermoBlowup.cold_grad_facts
#print axioms ThermoBlowup.cold_muPb_le
#print axioms ThermoBlowup.cold_reaction_small
#print axioms ThermoBlowup.cold_forcing_u
#print axioms ThermoBlowup.cold_forcing_v
#print axioms ThermoBlowup.Coupling.env_absorb
#print axioms ThermoBlowup.Coupling.coldgrad_sup_absorbed
#print axioms ThermoBlowup.cold_zeta_weight
#print axioms ThermoBlowup.deriv_even_zero
#print axioms ThermoBlowup.cold_env_deriv
#print axioms ThermoBlowup.cold_small_const
#print axioms ThermoBlowup.cold_slow_arith
#print axioms ThermoBlowup.cold_env_slow
#print axioms ThermoBlowup.exp_kappa_u
#print axioms ThermoBlowup.cold_final_u
#print axioms ThermoBlowup.cold_final_v
#print axioms ThermoBlowup.cold_grad_chart_data
#print axioms ThermoBlowup.coldgradv5_physical_family
#print axioms ThermoBlowup.intervalIntegral_le_of_bound
#print axioms ThermoBlowup.cold_physical_conclusions
#print axioms ThermoBlowup.cold_physical_scales
#print axioms ThermoBlowup.coldgradv5_physical_family_full
-- LocalCoupling: interior gradient estimates from undifferentiated forcing
#print axioms ThermoBlowup.Coupling.local_coupling_comparison
#print axioms ThermoBlowup.Coupling.hasDerivAt_quad
#print axioms ThermoBlowup.Coupling.locBar_hasDerivAt_x
#print axioms ThermoBlowup.Coupling.locBar_hasDerivAt_y
#print axioms ThermoBlowup.Coupling.locBar_hasDerivAt_s
#print axioms ThermoBlowup.Coupling.locBar_hasDerivAt_h
#print axioms ThermoBlowup.Coupling.locBar_hasDerivAt_hh
#print axioms ThermoBlowup.Coupling.local_gradient_upper
#print axioms ThermoBlowup.Coupling.local_gradient_estimate
-- StripFacts: the reference profile on logarithmic strips
#print axioms ThermoBlowup.StripFacts
#print axioms ThermoBlowup.innerTheta_le_one_add_abs'
#print axioms ThermoBlowup.strip_change_scale
#print axioms ThermoBlowup.strip_grad_arith
#print axioms ThermoBlowup.strip_grad_arith'
#print axioms ThermoBlowup.log_strip_facts
-- ColdGradStrip: Lemma coldgradv5:strip for the constructed family
#print axioms ThermoBlowup.le_of_interior_deriv_nonneg
#print axioms ThermoBlowup.abs_sub_le_of_interior_deriv_bound
#print axioms ThermoBlowup.strip_time_compare
#print axioms ThermoBlowup.strip_x_near_one
#print axioms ThermoBlowup.strip_cylinder_mem
#print axioms ThermoBlowup.qbC_nonneg
#print axioms ThermoBlowup.strip_reaction
#print axioms ThermoBlowup.strip_forcing
#print axioms ThermoBlowup.strip_final_arith
#print axioms ThermoBlowup.strip_point
#print axioms ThermoBlowup.StripSmall
#print axioms ThermoBlowup.mul_rpow_neg_le_one
#print axioms ThermoBlowup.strip_small
#print axioms ThermoBlowup.strip_cyl_time
#print axioms ThermoBlowup.strip_cyl_forcing
#print axioms ThermoBlowup.strip_scalar_core
#print axioms ThermoBlowup.strip_cyl_scale
#print axioms ThermoBlowup.strip_one_le
#print axioms ThermoBlowup.strip_conclude
#print axioms ThermoBlowup.coldgradv5_strip_family
-- DynColdStrip: Lemma coldgradv5:strip along the chart
#print axioms ThermoBlowup.DynCold.joint_continuousOn_of_param_lipschitz
#print axioms ThermoBlowup.DynCold.refW_lipschitz_param_all
#print axioms ThermoBlowup.DynCold.refF_log_lipschitz_param
#print axioms ThermoBlowup.DynCold.refWF_joint_continuousOn
#print axioms ThermoBlowup.DynCold.rawZ_continuousOn_strip
#print axioms ThermoBlowup.DynCold.coldgradv5_strip_chart
-- DynColdPhysical: Corollary coldgradv5:physical along the chart
#print axioms ThermoBlowup.DynCold.setIntegral_Icc_eq_interval
#print axioms ThermoBlowup.DynCold.coldgradv5_physical_chart
-- GlobalProfileBounds: global bounds for the reference profile
#print axioms ThermoBlowup.global_profile_bounds
-- DynHotReserve: Corollary hottempv5:reserve
#print axioms ThermoBlowup.DynCold.one_add_sq_le_exp
#print axioms ThermoBlowup.DynCold.xTildeNorm_le_of_linear
#print axioms ThermoBlowup.DynCold.reserve_cap_core
#print axioms ThermoBlowup.DynCold.reserve_point_core
#print axioms ThermoBlowup.DynCold.hottempv5_reserve_chart
-- SteadySmooth: smoothness of classical steady profiles
#print axioms ThermoBlowup.SteadyProfile.contDiff_ext
#print axioms ThermoBlowup.refProfile_contDiff
-- DynHotInitialData: Proposition hottempv5:initialdata
#print axioms ThermoBlowup.DynCold.far_fuel_bound
#print axioms ThermoBlowup.DynCold.hotFlattening_range
#print axioms ThermoBlowup.DynCold.profF_abs
#print axioms ThermoBlowup.DynCold.profW_abs
#print axioms ThermoBlowup.DynCold.base_rawZu
#print axioms ThermoBlowup.DynCold.base_rawZv
#print axioms ThermoBlowup.DynCold.base_raw_vanish
#print axioms ThermoBlowup.DynCold.base_admissible
#print axioms ThermoBlowup.DynCold.growth_core
#print axioms ThermoBlowup.DynCold.hottempv5_initialdata_holds
#print axioms ThermoBlowup.DynCold.base_fullFuel
#print axioms ThermoBlowup.DynCold.base_Xi_large
#print axioms ThermoBlowup.DynCold.base_fuel_dominated
#print axioms ThermoBlowup.DynCold.base_exterior_fuel
#print axioms ThermoBlowup.DynCold.base_strip_fuel
-- NearMultipliers: the multipliers of Theorem reactbridgev5:near
#print axioms ThermoBlowup.exp_five_thirds_le
#print axioms ThermoBlowup.near_interval
#print axioms ThermoBlowup.near_temp_deriv
#print axioms ThermoBlowup.near_temperature
#print axioms ThermoBlowup.near_timeexp
#print axioms ThermoBlowup.near_E_diff
#print axioms ThermoBlowup.near_r_diff
#print axioms ThermoBlowup.near_strip_fuel
#print axioms ThermoBlowup.cube_rpow_le
#print axioms ThermoBlowup.exp_neg_log_scale
#print axioms ThermoBlowup.near_cold_fuel
#print axioms ThermoBlowup.near_hot_fuel
#print axioms ThermoBlowup.near_fuel_multiplier
#print axioms ThermoBlowup.near_temp_multiplier
#print axioms ThermoBlowup.gw_le_gw_half
#print axioms ThermoBlowup.gw_poly_le_gw_half
#print axioms ThermoBlowup.gw_strip_le
#print axioms ThermoBlowup.integral_Ioi_indicator_Icc_le
#print axioms ThermoBlowup.near_pointwise_arith
#print axioms ThermoBlowup.near_integrate
#print axioms ThermoBlowup.near_final_arith
-- ReactBridgeNear: Theorem reactbridgev5:near for the constructed family
#print axioms ThermoBlowup.near_E_le
#print axioms ThermoBlowup.near_continuousOn
#print axioms ThermoBlowup.reactbridge_near_family
-- DynReactBridgeNear: Theorem reactbridgev5:near, final forms
#print axioms ThermoBlowup.reaction_factorization
#print axioms ThermoBlowup.rpow_neg_scale_le
#print axioms ThermoBlowup.reactbridge_near_family_max
#print axioms ThermoBlowup.DynCold.gwHalf_eq
#print axioms ThermoBlowup.DynCold.profEvalE_of_nonneg
#print axioms ThermoBlowup.DynCold.profF_of_nonneg
#print axioms ThermoBlowup.DynCold.reactbridgev5_near_explicit
#print axioms ThermoBlowup.DynCold.reactbridgev5_near_holds
-- HotTempGradientWeak: Theorem hottempgradv5:theorem under pointwise regularity
#print axioms ThermoBlowup.region_local_gradient_weak
#print axioms ThermoBlowup.region_local_gradient_weak_one
#print axioms ThermoBlowup.SlowChartO
#print axioms ThermoBlowup.SlowChart.toO
#print axioms ThermoBlowup.SlowChartO.compare
#print axioms ThermoBlowup.SlowChartO.cut_motion
#print axioms ThermoBlowup.hot_temp_gradient_weak
#print axioms ThermoBlowup.hot_temp_gradient_full_weak
#print axioms ThermoBlowup.hot_temp_gradient_raw_weak
-- HotFuelGradientWeak: Theorem hotfuelgradv5:theorem and Corollary hotfuelgradv5:gaussian under pointwise regularity
#print axioms ThermoBlowup.SlowChartO.xi_log
#print axioms ThermoBlowup.fuel_window_weak
#print axioms ThermoBlowup.HotFuelChartW
#print axioms ThermoBlowup.HotFuelChart.toW
#print axioms ThermoBlowup.fuel_compare_weak
#print axioms ThermoBlowup.hot_fuel_cylinders_weak
#print axioms ThermoBlowup.hot_fuel_gradient_weak
#print axioms ThermoBlowup.hot_fuel_gaussian_weak
-- HotFuelInitialWide: Corollary hotfuelv5:initial for every sufficiently wide hot cut
#print axioms ThermoBlowup.hot_fuel_initial_family_wide
-- DynHotTempGrad: Theorem hottempgradv5:theorem along the chart
#print axioms ThermoBlowup.DynCold.chart_scalar_continuousOn
#print axioms ThermoBlowup.DynCold.raw_continuousOn_all
#print axioms ThermoBlowup.DynCold.chart_slowO
#print axioms ThermoBlowup.DynCold.posPoly_sum_le
#print axioms ThermoBlowup.DynCold.posPoly_dominate
#print axioms ThermoBlowup.DynCold.exp_two_le_eight
#print axioms ThermoBlowup.DynCold.hottempgradv5_chart
-- DynHotFuelGrad: Theorem hotfuelgradv5:theorem and Corollary hotfuelgradv5:gaussian along the chart
#print axioms ThermoBlowup.DynCold.barrier_form
#print axioms ThermoBlowup.DynCold.hotfuel_chart_core
#print axioms ThermoBlowup.DynCold.hotfuelgradv5_chart
#print axioms ThermoBlowup.DynCold.hotfuelgaussv5_chart
-- ColdGradFamilyTr: Corollary coldgradv5:physical with the trace envelope chosen after the cold cut
#print axioms ThermoBlowup.coldgradv5_physical_family_tr
#print axioms ThermoBlowup.coldgradv5_physical_family_full_tr
-- DynColdPhysicalTr: the same along the chart
#print axioms ThermoBlowup.DynCold.coldgradv5_physical_chart_tr
-- RawPrepAssembly: Theorem rawprepv5:theorem, the abstract regional assembly
#print axioms ThermoBlowup.momC
#print axioms ThermoBlowup.momC_nonneg
#print axioms ThermoBlowup.gw_anti_of_nonneg
#print axioms ThermoBlowup.rpow_le_pow_four
#print axioms ThermoBlowup.rpow_seven_halves_sq
#print axioms ThermoBlowup.rpow_five_halves_sq
#print axioms ThermoBlowup.integral_three_regions
#print axioms ThermoBlowup.tail_moment_le
#print axioms ThermoBlowup.rawK
#print axioms ThermoBlowup.rawK_pos
#print axioms ThermoBlowup.sq_le_of_abs_le
#print axioms ThermoBlowup.gw_le_one_of_nonneg
#print axioms ThermoBlowup.weighted_three_regions
#print axioms ThermoBlowup.natural_three_regions
#print axioms ThermoBlowup.rawprep_assembly
-- DynRawPrepAux: cutoff dilation lemmas and the hot potential bound along the chart
#print axioms ThermoBlowup.DynCold.posPoly_scale_le
#print axioms ThermoBlowup.DynCold.posPoly_mul_le
#print axioms ThermoBlowup.DynCold.physCutoff_deriv_bounded
#print axioms ThermoBlowup.DynCold.dilOp_cut_eq
#print axioms ThermoBlowup.DynCold.dilOp_cut_inner
#print axioms ThermoBlowup.DynCold.dilOp_cut_outer
#print axioms ThermoBlowup.DynCold.dilOp_cut_le
#print axioms ThermoBlowup.DynCold.lawQB_nonneg
#print axioms ThermoBlowup.DynCold.potential_core
#print axioms ThermoBlowup.DynCold.hot_potential_chart
-- DynRawPrep: Theorem rawprepv5:theorem along the chart of the physical solution
#print axioms ThermoBlowup.DynCold.rawprep_bridge
#print axioms ThermoBlowup.DynCold.rawprep_regional
#print axioms ThermoBlowup.DynCold.cut_scalar_facts
#print axioms ThermoBlowup.DynCold.mem_stripSet_of_cuts
#print axioms ThermoBlowup.DynCold.rawprep_envelope
#print axioms ThermoBlowup.DynCold.rawprep_final_poly
#print axioms ThermoBlowup.DynCold.x2Norm_rpow_weight_le
#print axioms ThermoBlowup.DynCold.chart_basic_facts
#print axioms ThermoBlowup.DynCold.rawprepv5_theorem_chart
-- DynCutSmall: Theorem cutresv6:small along the chart of the physical solution
#print axioms ThermoBlowup.DynCold.gwHalf_eq_gw
#print axioms ThermoBlowup.DynCold.gwHalf_tail_le
#print axioms ThermoBlowup.DynCold.gw_le_gwHalf
#print axioms ThermoBlowup.DynCold.tail_supported_bound
#print axioms ThermoBlowup.DynCold.cut_tail_component
#print axioms ThermoBlowup.DynCold.cut_tail_norm
#print axioms ThermoBlowup.DynCold.physCutoff_derivs_inner
#print axioms ThermoBlowup.DynCold.physCutoff_derivs_outer
#print axioms ThermoBlowup.DynCold.physCutoff_deriv2_bounded
#print axioms ThermoBlowup.DynCold.exp_sub_one_sub_abs_le
#print axioms ThermoBlowup.DynCold.exp_sub_one_abs_le
#print axioms ThermoBlowup.DynCold.five_term_abs
#print axioms ThermoBlowup.DynCold.cutres_annulus_real
#print axioms ThermoBlowup.DynCold.cutres_fixed_time
#print axioms ThermoBlowup.DynCold.barrier_le_sq
#print axioms ThermoBlowup.DynCold.fuel_grad_le_poly
#print axioms ThermoBlowup.DynCold.temp_grad_le_poly
#print axioms ThermoBlowup.DynCold.far_reference_real
#print axioms ThermoBlowup.DynCold.cut_const_le_exp
#print axioms ThermoBlowup.DynCold.cut_gauss_final
#print axioms ThermoBlowup.DynCold.exists_measurable_param_deriv
#print axioms ThermoBlowup.DynCold.hot_potential_chart_cut
#print axioms ThermoBlowup.DynCold.temp_value_abs
#print axioms ThermoBlowup.DynCold.gauss_rpow_weight_le
#print axioms ThermoBlowup.DynCold.cutres_envelope
#print axioms ThermoBlowup.DynCold.cutres_M_le
#print axioms ThermoBlowup.DynCold.ref_far_envelopes
#print axioms ThermoBlowup.DynCold.chart_scalar_facts
#print axioms ThermoBlowup.DynCold.cutresv6_small_chart
-- DynHotFuelPrep: Corollary hotfuelgradv5:prepared along the chart of the physical solution
#print axioms ThermoBlowup.remote_fuel_gradient
#print axioms ThermoBlowup.DynCold.exp_half_le_two
#print axioms ThermoBlowup.DynCold.integral_le_tail_moment
#print axioms ThermoBlowup.DynCold.hotK_facts
#print axioms ThermoBlowup.DynCold.hotPreparedOn_of_pointwise
#print axioms ThermoBlowup.DynCold.HotPreparedOn.mono
#print axioms ThermoBlowup.DynCold.hot_region_pointwise
#print axioms ThermoBlowup.DynCold.barrier_le_sharp
#print axioms ThermoBlowup.DynCold.value_term_pointwise
#print axioms ThermoBlowup.DynCold.remote_pointwise
#print axioms ThermoBlowup.DynCold.remote_absorb
#print axioms ThermoBlowup.DynCold.flattened_potential
#print axioms ThermoBlowup.DynCold.cutPoint_max_scale
#print axioms ThermoBlowup.DynCold.coarse_initial_of_reference
#print axioms ThermoBlowup.DynCold.hotfuelgradv5_prepared_chart
#print axioms ThermoBlowup.DynCold.scalar_prepared_of_regions
#print axioms ThermoBlowup.DynCold.hotfuelgradv5_prepared_scalar_chart
-- FimiPinFamily: Lemma fimiv7:pinderivative (general column and constructed family)
#print axioms ThermoBlowup.PinDer.tsupport_gap
#print axioms ThermoBlowup.PinDer.pin_window
#print axioms ThermoBlowup.PinDer.mem_pin_iff
#print axioms ThermoBlowup.PinDer.pin_endpoints_le
#print axioms ThermoBlowup.PinDer.pin_integral_localize
#print axioms ThermoBlowup.PinDer.pin_integral_bound
#print axioms ThermoBlowup.PinDer.pin_abs_sub_one
#print axioms ThermoBlowup.PinDer.pin_integral_hasDerivAt
#print axioms ThermoBlowup.PinDer.pin_integral_column_hasDerivAt
#print axioms ThermoBlowup.PinDer.quotient_three_terms
#print axioms ThermoBlowup.PinDer.fimiv7_pinderivative_general
#print axioms ThermoBlowup.PinDer.pinFnAt_eq_quotient
#print axioms ThermoBlowup.PinDer.tsupport_pinWeight
#print axioms ThermoBlowup.PinDer.fimiv7_pinderivative_family
-- FimiSpectral: spectral data of the frozen augmented operator (operator part of fimiv7:spectral)
#print axioms ThermoBlowup.FimiSpec.row_resolvent
#print axioms ThermoBlowup.FimiSpec.row_rieszP_in
#print axioms ThermoBlowup.FimiSpec.row_rieszP_out
#print axioms ThermoBlowup.FimiSpec.row_column_eq_zero
#print axioms ThermoBlowup.FimiSpec.rieszP_eq_sum_of_simple
#print axioms ThermoBlowup.FimiSpec.finrank_rieszP_of_simple
#print axioms ThermoBlowup.FimiSpec.rieszP_eq_of_simple
#print axioms ThermoBlowup.FimiSpec.only_of_rank_one
#print axioms ThermoBlowup.FimiSpec.exists_row_of_rank_one
#print axioms ThermoBlowup.FimiSpec.rieszP_congr
#print axioms ThermoBlowup.FimiSpec.art_apply
#print axioms ThermoBlowup.FimiSpec.art_eigen_out
#print axioms ThermoBlowup.FimiSpec.art_range
#print axioms ThermoBlowup.FimiSpec.art_riesz
#print axioms ThermoBlowup.FimiSpec.art_eigen_cases
#print axioms ThermoBlowup.FimiSpec.not_mem_nonEig_art
#print axioms ThermoBlowup.FimiSpec.augCol_coe
#print axioms ThermoBlowup.FimiSpec.augRow_apply
#print axioms ThermoBlowup.FimiSpec.augRow_eq
#print axioms ThermoBlowup.FimiSpec.aug_eigen_iff
#print axioms ThermoBlowup.FimiSpec.aug_eigen
#print axioms ThermoBlowup.FimiSpec.aug_neg_P
#print axioms ThermoBlowup.FimiSpec.not_mem_nonEig_aug
#print axioms ThermoBlowup.FimiSpec.aug_row
#print axioms ThermoBlowup.FimiSpec.augRow_augCol
#print axioms ThermoBlowup.FimiSpec.art_row
#print axioms ThermoBlowup.FimiSpec.aug_geo
#print axioms ThermoBlowup.FimiSpec.mode_cases
#print axioms ThermoBlowup.FimiSpec.frozenSpectralData_of
#print axioms ThermoBlowup.FimiSpec.FrozenSpectralData.congr
-- FimiSpectralFamily: Lemma fimiv7:spectral for the constructed family
#print axioms ThermoBlowup.FimiSpec.maxScale_ratio
#print axioms ThermoBlowup.FimiSpec.pow_div_scale
#print axioms ThermoBlowup.FimiSpec.refA_lt_refP
#print axioms ThermoBlowup.FimiSpec.toLpOU_eq_toH
#print axioms ThermoBlowup.FimiSpec.ouRep_toH
#print axioms ThermoBlowup.FimiSpec.refColAt_facts
#print axioms ThermoBlowup.FimiSpec.modes_of_rank_one
#print axioms ThermoBlowup.FimiSpec.linOp_eq
#print axioms ThermoBlowup.FimiSpec.five_modes_family
#print axioms ThermoBlowup.FimiSpec.frozenSpectral_of_modes
#print axioms ThermoBlowup.FimiSpec.fimiv7_spectral_family
#print axioms ThermoBlowup.FimiSpec.pinX_real
#print axioms ThermoBlowup.FimiSpec.ellCLM_phi
#print axioms ThermoBlowup.FimiSpec.phiAug_eq
#print axioms ThermoBlowup.FimiSpec.psiAug_eq
#print axioms ThermoBlowup.FimiSpec.five_spectral
#print axioms ThermoBlowup.FimiSpec.fimiv7_spectral_statement_holds
-- FimiReduced: Lemma fimiv7:reduced for the constructed family
#print axioms ThermoBlowup.FimiRed.contour_observation
#print axioms ThermoBlowup.FimiRed.contour_observation_bound
#print axioms ThermoBlowup.FimiRed.contour_norm_bound
#print axioms ThermoBlowup.FimiRed.pinned_contour
#print axioms ThermoBlowup.FimiRed.y0Norm_congr_profile
#print axioms ThermoBlowup.FimiRed.pinX_congr
#print axioms ThermoBlowup.FimiRed.pinProj_congr
#print axioms ThermoBlowup.FimiRed.toLpOU_congr
#print axioms ThermoBlowup.FimiRed.refCol_asm
#print axioms ThermoBlowup.FimiRed.preparedLow_mono
#print axioms ThermoBlowup.FimiRed.preparedLow_smul
#print axioms ThermoBlowup.FimiRed.preparedLow_nonneg
#print axioms ThermoBlowup.FimiRed.y0Norm_smul
#print axioms ThermoBlowup.FimiRed.pinned_smul
#print axioms ThermoBlowup.FimiRed.low_observation
#print axioms ThermoBlowup.FimiRed.reduced_of_circle
#print axioms ThermoBlowup.FimiRed.fimiv7_reduced_family
-- FastColReal: the fast column, real-variable analysis (uc8:fastcol, rc9:fastloc)
#print axioms ThermoBlowup.FastCol.evenExt_hasDerivAt'
#print axioms ThermoBlowup.FastCol.oddExt_hasDerivAt'
#print axioms ThermoBlowup.FastCol.FastHyp.basic
#print axioms ThermoBlowup.FastCol.ColODE.op
#print axioms ThermoBlowup.FastCol.ColODE.diff
#print axioms ThermoBlowup.FastCol.hot_step
#print axioms ThermoBlowup.FastCol.global_values
#print axioms ThermoBlowup.FastCol.FastHyp.pt
#print axioms ThermoBlowup.FastCol.deriv_near
#print axioms ThermoBlowup.FastCol.ColODE.contg
#print axioms ThermoBlowup.FastCol.deriv_global
#print axioms ThermoBlowup.FastCol.cold_localization
#print axioms ThermoBlowup.FastCol.hot_localization_values
#print axioms ThermoBlowup.FastCol.hot_localization_deriv
-- FastColOp: eigenvectors of the realized operator solve the column equations; the energy step
#print axioms ThermoBlowup.FastCol.gmL_eq_ouW
#print axioms ThermoBlowup.FastCol.evenExt_of_nonneg
#print axioms ThermoBlowup.FastCol.integrableOn_ouW_of_bdd
#print axioms ThermoBlowup.FastCol.flux_comp
#print axioms ThermoBlowup.FastCol.colODE_of_eigen
#print axioms ThermoBlowup.FastCol.fast_energy
#print axioms ThermoBlowup.FastCol.fast_values
-- FastColFamily: profile facts at the scale P_b and the working bounds of the fast column
#print axioms ThermoBlowup.FastCol.exists_log_pow_le
#print axioms ThermoBlowup.FastCol.rpow_neg_eq_exp
#print axioms ThermoBlowup.FastCol.fast_thresholds
#print axioms ThermoBlowup.FastCol.fastProfile_family
#print axioms ThermoBlowup.FastCol.FastProfile.fastHyp
#print axioms ThermoBlowup.FastCol.fuelHyp_family
#print axioms ThermoBlowup.FastCol.column_bounds
#print axioms ThermoBlowup.FastCol.norm_le_two
#print axioms ThermoBlowup.FastCol.fastcol_core
-- FastColumn: pointwise bounds and localization of the fast column for the constructed family
#print axioms ThermoBlowup.FastCol.fast_arith
#print axioms ThermoBlowup.FastCol.fastcol_bounds_family
-- FastColumnNorms: the norms of the fast column for the constructed family
#print axioms ThermoBlowup.FastCol.tail_moment
#print axioms ThermoBlowup.FastCol.dilation_bound
#print axioms ThermoBlowup.FastCol.norm_toLpOU_sq
#print axioms ThermoBlowup.FastCol.obsStrip_le_two
#print axioms ThermoBlowup.FastCol.fastcol_norms_family
-- FastColumnThm: Lemmas uc8:fastcol and rc9:fastloc for the constructed family
#print axioms ThermoBlowup.FastCol.fast_eigenvalue_family
#print axioms ThermoBlowup.FastCol.FastEigenvalue.bounds
#print axioms ThermoBlowup.FastCol.norm_le_one_of_sq
#print axioms ThermoBlowup.FastCol.uc8_fastcol_family
#print axioms ThermoBlowup.FastCol.rc9_fastloc_family
-- FaRegional: the scaling column F_a and its derivative, region by region, for the constructed family
#print axioms ThermoBlowup.FastCol.cold_flux_bounds
#print axioms ThermoBlowup.FastCol.cold_Fa_deriv
#print axioms ThermoBlowup.FastCol.Fa_hasDerivAt
#print axioms ThermoBlowup.FastCol.direct_at_Pb
#print axioms ThermoBlowup.FastCol.edge_weights
#print axioms ThermoBlowup.FastCol.strip_Fa_deriv
#print axioms ThermoBlowup.FastCol.hot_Fa_fuel
#print axioms ThermoBlowup.FastCol.faRegional_at
#print axioms ThermoBlowup.FastCol.faRegional_family
-- FastRemainder: Corollary rc9:fast for the constructed family
#print axioms ThermoBlowup.FastCol.refFaU_eq
#print axioms ThermoBlowup.FastCol.refFaV_eq
#print axioms ThermoBlowup.FastCol.refFa_deriv
#print axioms ThermoBlowup.FastCol.weight_shift
#print axioms ThermoBlowup.FastCol.ouW_le_one'
#print axioms ThermoBlowup.FastCol.rc9_fast_family
-- EdgeLayerFamily: Lemma rc9:layer for the constructed family
#print axioms ThermoBlowup.EdgeFam.layerN2_eval
#print axioms ThermoBlowup.EdgeFam.posPoly_pow_eval
#print axioms ThermoBlowup.EdgeFam.layerNe_eval
#print axioms ThermoBlowup.EdgeFam.layerN_eval
#print axioms ThermoBlowup.EdgeFam.posPoly_eval_zero
#print axioms ThermoBlowup.EdgeFam.mu_compare
#print axioms ThermoBlowup.EdgeFam.Pstar_compare
#print axioms ThermoBlowup.EdgeFam.log_N2_le
#print axioms ThermoBlowup.EdgeFam.rc9_layer_family
#print axioms ThermoBlowup.EdgeFam.rc9_layer_statement_holds
-- FrameColCold: Theorem uc8:pinned, Step 1 (the cold side) for real frame columns
#print axioms ThermoBlowup.FrameCol.FrameHyp.basic
#print axioms ThermoBlowup.FrameCol.FrameHyp.eps
#print axioms ThermoBlowup.FrameCol.gaussW_anti
#print axioms ThermoBlowup.FrameCol.ratio_le_one
#print axioms ThermoBlowup.FrameCol.weight_ratio
#print axioms ThermoBlowup.FrameCol.weight_inv
#print axioms ThermoBlowup.FrameCol.cold_values
#print axioms ThermoBlowup.FrameCol.cold_two
#print axioms ThermoBlowup.FrameCol.flux_hasDerivAt
#print axioms ThermoBlowup.FrameCol.cold_flux
#print axioms ThermoBlowup.FrameCol.cold_deriv
#print axioms ThermoBlowup.FrameCol.cold_lower
-- FrameColHot: Theorem uc8:pinned, Steps 2 and 4' (the hot side) for real frame columns
#print axioms ThermoBlowup.FrameCol.weighted_sup
#print axioms ThermoBlowup.FrameCol.frame_hot_step
#print axioms ThermoBlowup.FrameCol.hot_coarse
#print axioms ThermoBlowup.FrameCol.hot_fuel
#print axioms ThermoBlowup.FrameCol.hot_temp
#print axioms ThermoBlowup.FrameCol.hot_grad
#print axioms ThermoBlowup.FrameCol.strip_grad
-- FrameColNorms: the X-norm from pointwise bounds in three zones; the weighted cold bounds
#print axioms ThermoBlowup.FrameCol.scale_exp
#print axioms ThermoBlowup.FrameCol.three_zone_sq
#print axioms ThermoBlowup.FrameCol.three_zone_norm
#print axioms ThermoBlowup.FrameCol.cold_weight
#print axioms ThermoBlowup.FrameCol.cold_sq
#print axioms ThermoBlowup.FrameCol.cold_weight_deriv
#print axioms ThermoBlowup.FrameCol.cold_deriv_sq
-- FrameColComplex: the frame-column bounds for complex columns
#print axioms ThermoBlowup.FrameCol.exists_aligned
#print axioms ThermoBlowup.FrameCol.sq_le_two
#print axioms ThermoBlowup.FrameCol.CplxCol.re
#print axioms ThermoBlowup.FrameCol.CplxCol.im
#print axioms ThermoBlowup.FrameCol.cplx_cold
#print axioms ThermoBlowup.FrameCol.cplx_lower
#print axioms ThermoBlowup.FrameCol.cplx_hot
#print axioms ThermoBlowup.FrameCol.cplx_strip
-- FrameProfile: the profile facts used for the frame columns of the constructed family
#print axioms ThermoBlowup.FrameCol.maxScale_near
#print axioms ThermoBlowup.FrameCol.edge_pos
#print axioms ThermoBlowup.FrameCol.thw_eq
#print axioms ThermoBlowup.FrameCol.frameData_family
-- FrameStrip: Theorem uc8:pinned, Steps 3 and 4 (the strip)
#print axioms ThermoBlowup.FrameCol.strip_poly
#print axioms ThermoBlowup.FrameCol.frame_strip
-- FrameCore: the pointwise bounds of the frame columns of the constructed family
#print axioms ThermoBlowup.FrameCol.eps_pow
#print axioms ThermoBlowup.FrameCol.FrameData.frameHyp
#print axioms ThermoBlowup.FrameCol.eq_zero_of_rep
#print axioms ThermoBlowup.FrameCol.frame_core_family
-- FrameNorms: the norms of the frame columns of the constructed family
#print axioms ThermoBlowup.FrameCol.edge_mass
#print axioms ThermoBlowup.FrameCol.rep_norm_sq
#print axioms ThermoBlowup.FrameCol.FrameData.zones
#print axioms ThermoBlowup.FrameCol.weighted_fuel
#print axioms ThermoBlowup.FrameCol.frame_norms_family
-- FramePinned: Theorem uc8:pinned for the constructed family
#print axioms ThermoBlowup.FrameCol.frame_eigenvalues_family
#print axioms ThermoBlowup.FrameCol.one_le_frameVarpi
#print axioms ThermoBlowup.FrameCol.uc8_pinned_family
-- FrameSource: the scaling identity pointwise and interior derivative bounds with a source
#print axioms ThermoBlowup.FrameCol.Fa_second
#print axioms ThermoBlowup.FrameCol.hasDerivAt_of_re_im
#print axioms ThermoBlowup.FrameCol.CplxCol.hasDeriv
#print axioms ThermoBlowup.FrameCol.interior_deriv
#print axioms ThermoBlowup.FrameCol.strip_source_grad
-- FrameRemainder: Proposition rc9:frames for the constructed family
#print axioms ThermoBlowup.FrameCol.gaussW_eq_ouW
#print axioms ThermoBlowup.FrameCol.weight_rpow
#print axioms ThermoBlowup.FrameCol.varpi_lower
#print axioms ThermoBlowup.FrameCol.FrameEigenvalues.range
#print axioms ThermoBlowup.FrameCol.eigen_cplxCol
#print axioms ThermoBlowup.FrameCol.frameDelta_bounds
#print axioms ThermoBlowup.FrameCol.chi_strip_deriv
#print axioms ThermoBlowup.FrameCol.cold_derivs
#print axioms ThermoBlowup.FrameCol.layerN_le
#print axioms ThermoBlowup.FrameCol.rc9_frames_family
-- FimiLambda2: Corollary fimiv7:lambda2 for the constructed family
#print axioms ThermoBlowup.FimiTwo.linOp_refCol
#print axioms ThermoBlowup.FimiTwo.refF0_prepared
#print axioms ThermoBlowup.FimiTwo.mu_sqrt_small
#print axioms ThermoBlowup.FimiTwo.shifted_column
#print axioms ThermoBlowup.FimiTwo.fimiv7_lambda2_family
-- CentralNamed: the central eigenvalues of the constructed family and the scale of their columns
#print axioms ThermoBlowup.CentralCol.central_eigenvalues_family
#print axioms ThermoBlowup.CentralCol.direct_scale_near
#print axioms ThermoBlowup.CentralCol.cut_compare
-- CentralRaw: identification and pointwise facts of the central columns
#print axioms ThermoBlowup.CentralCol.CentralEigenvalues.ident
#print axioms ThermoBlowup.CentralCol.cutPoint_mono
#print axioms ThermoBlowup.CentralCol.central_raw_of
#print axioms ThermoBlowup.CentralCol.CentralRaw.congr
#print axioms ThermoBlowup.CentralCol.rep_norm_smul
#print axioms ThermoBlowup.CentralCol.linOp_eq_of_profile
#print axioms ThermoBlowup.CentralCol.weak_size
#print axioms ThermoBlowup.CentralCol.central_raw_family
#print axioms ThermoBlowup.CentralCol.central_columns_exist
-- CentralCore: the pointwise bounds of the pinned central columns
#print axioms ThermoBlowup.CentralCol.l1_cold
#print axioms ThermoBlowup.CentralCol.temp_flux
#print axioms ThermoBlowup.CentralCol.value_of_deriv
#print axioms ThermoBlowup.CentralCol.value_cold
#print axioms ThermoBlowup.CentralCol.hot_Fa_values
#print axioms ThermoBlowup.CentralCol.central_core_family
-- CentralNorms: filteredprepv6:pinned, filteredprepv6:columns, centralpinv4:theorem
#print axioms ThermoBlowup.CentralCol.momC_nonneg
#print axioms ThermoBlowup.CentralCol.zone_integral
#print axioms ThermoBlowup.CentralCol.zone_norm
#print axioms ThermoBlowup.CentralCol.CentralBounds.dil_pointwise
#print axioms ThermoBlowup.CentralCol.strip_mass
#print axioms ThermoBlowup.CentralCol.CentralBounds.dil_norm
#print axioms ThermoBlowup.CentralCol.CentralBounds.dil_natural
#print axioms ThermoBlowup.CentralCol.CentralBounds.wide_norm
#print axioms ThermoBlowup.CentralCol.CentralBounds.y0_norm
#print axioms ThermoBlowup.CentralCol.CentralBounds.congr
#print axioms ThermoBlowup.CentralCol.central_pinned_core
#print axioms ThermoBlowup.CentralCol.filteredprepv6_pinned_family
#print axioms ThermoBlowup.CentralCol.filteredprepv6_columns_family
-- CentralAmp: Proposition rc9:amp and Corollary rc9:relfour for the constructed family
#print axioms ThermoBlowup.CentralCol.rc9_amp_family
#print axioms ThermoBlowup.CentralCol.relative_fuel_pb
#print axioms ThermoBlowup.CentralCol.FrameData.fuel_lower
#print axioms ThermoBlowup.CentralCol.relative_column_family
#print axioms ThermoBlowup.CentralCol.pinned_rep
#print axioms ThermoBlowup.CentralCol.varpi_two_le
#print axioms ThermoBlowup.CentralCol.rc9_relfour_family
-- DynColdGradPoint: the cold scalar gradient along the chart without the dilation factor
#print axioms ThermoBlowup.DynCold.coldgradv5_gradient_chart_tr
-- DynRawValues: bundled regional hypotheses, value envelope of the raw field along the chart
#print axioms ThermoBlowup.DynCold.value_of_grad
#print axioms ThermoBlowup.DynCold.rawvalue_regional
#print axioms ThermoBlowup.DynCold.rawvalue_poly
#print axioms ThermoBlowup.DynCold.raw_values_chart
#print axioms ThermoBlowup.DynCold.rawprep_bundled
-- CentralPairs: the central modes with their dual rows
#print axioms ThermoBlowup.CentralCol.central_amp_lower
#print axioms ThermoBlowup.CentralCol.CentralPair.biorth
#print axioms ThermoBlowup.CentralCol.central_rows_family
-- CentralCompat: Proposition filteredprepv6:compatibility for the constructed family
#print axioms ThermoBlowup.CentralCol.pinCLM_eq_of_ae
#print axioms ThermoBlowup.CentralCol.pin_local_family
#print axioms ThermoBlowup.CentralCol.filteredprepv6_compatibility_of
#print axioms ThermoBlowup.CentralCol.filteredprepv6_compatibility_family
-- ColumnBounds: column bounds, the dilation of the scaling column
#print axioms ThermoBlowup.CentralCol.toLpOU_add_le
#print axioms ThermoBlowup.CentralCol.toLpOU_smul_eq
#print axioms ThermoBlowup.CentralCol.ae_pos_ouMeasure
#print axioms ThermoBlowup.CentralCol.ColBound.smul
#print axioms ThermoBlowup.CentralCol.ColBound.add
#print axioms ThermoBlowup.CentralCol.ColBound.congr
#print axioms ThermoBlowup.CentralCol.ColBound.mono
#print axioms ThermoBlowup.CentralCol.stripSet_eq_obsStrip
#print axioms ThermoBlowup.CentralCol.weighted_rep
#print axioms ThermoBlowup.CentralCol.obs_of_y0Norm
#print axioms ThermoBlowup.CentralCol.Fa_dilation_family
#print axioms ThermoBlowup.CentralCol.colBound_family
-- FilteredField: the projected and filtered field at a fixed profile
#print axioms ThermoBlowup.CentralCol.FilteredField.identity
#print axioms ThermoBlowup.CentralCol.memLp_of_wide
#print axioms ThermoBlowup.CentralCol.filtered_colBound
#print axioms ThermoBlowup.CentralCol.ouW_eq_gw
#print axioms ThermoBlowup.CentralCol.ouW_eq_gwNu
#print axioms ThermoBlowup.CentralCol.ouW_eq_gwHalf
#print axioms ThermoBlowup.CentralCol.sq_integral_of_memLp
#print axioms ThermoBlowup.CentralCol.memLp_of_sq
#print axioms ThermoBlowup.CentralCol.x2Norm_le_two
#print axioms ThermoBlowup.CentralCol.norm_scale
#print axioms ThermoBlowup.CentralCol.ColBound.final
#print axioms ThermoBlowup.CentralCol.tail_of_prepFnNorm
#print axioms ThermoBlowup.CentralCol.real_colBound
#print axioms ThermoBlowup.CentralCol.budget_eq
#print axioms ThermoBlowup.CentralCol.filtered_fixed
-- FilteredChart: filteredprepv6:rawreserve, filteredprepv6:theorem, filteredprepv6:nearby along the chart
#print axioms ThermoBlowup.CentralCol.profEvalE_family
#print axioms ThermoBlowup.CentralCol.raw_colBound_chart
#print axioms ThermoBlowup.CentralCol.ColBound.real_norms
#print axioms ThermoBlowup.CentralCol.modal_budget_fixed
#print axioms ThermoBlowup.CentralCol.filteredprepv6_rawreserve_chart
#print axioms ThermoBlowup.CentralCol.filteredprepv6_theorem_chart
#print axioms ThermoBlowup.CentralCol.preparedBound_of_prepFnNorm
#print axioms ThermoBlowup.CentralCol.exists_posPoly_rpow
#print axioms ThermoBlowup.CentralCol.filteredprepv6_nearby_chart
-- CentralNorms: the versions for given central eigenvalues
#print axioms ThermoBlowup.CentralCol.filteredprepv6_pinned_of
#print axioms ThermoBlowup.CentralCol.filteredprepv6_columns_of
-- ModesFamily: the named eigenvalues, the five-mode package and the profile family of the constructed family
#print axioms ThermoBlowup.Modes.central_unique
#print axioms ThermoBlowup.Modes.frame_unique
#print axioms ThermoBlowup.Modes.fast_unique
#print axioms ThermoBlowup.Modes.NamedEigenvalues.eq_central
#print axioms ThermoBlowup.Modes.NamedEigenvalues.eq_frame
#print axioms ThermoBlowup.Modes.NamedEigenvalues.eq_fast
#print axioms ThermoBlowup.Modes.named_eigenvalues_family
#print axioms ThermoBlowup.Modes.isRealPair_of_star
#print axioms ThermoBlowup.Modes.ouRep_smul_dom
#print axioms ThermoBlowup.Modes.IsRealPair.smul
#print axioms ThermoBlowup.Modes.exists_real_eigen
#print axioms ThermoBlowup.Modes.fiveModeData_of
#print axioms ThermoBlowup.Modes.exists_fiveModeData
#print axioms ThermoBlowup.Modes.frame_pin_ne_zero
#print axioms ThermoBlowup.Modes.exists_profileFamily
-- ModesFrozen: the frozen augmented operator of a named profile family, the formula uc8:trickformula
#print axioms ThermoBlowup.Modes.psi_linOp
#print axioms ThermoBlowup.Modes.isModeSystem_five
#print axioms ThermoBlowup.Modes.phi_ne_zero
#print axioms ThermoBlowup.Modes.augLinOp_apply
#print axioms ThermoBlowup.Modes.trick_five
#print axioms ThermoBlowup.Modes.IsNamed.centralPair
#print axioms ThermoBlowup.Modes.IsNamed.frozen
#print axioms ThermoBlowup.Modes.IsNamed.unstable_riesz
#print axioms ThermoBlowup.Modes.IsNamed.uc8_trick
-- ModesColumns: the columns as classical functions, their transfer to other profiles, uc8:trickcolumn
#print axioms ThermoBlowup.Modes.flux_poly_bound
#print axioms ThermoBlowup.Modes.eigen_deriv_poly
#print axioms ThermoBlowup.Modes.eigen_classical
#print axioms ThermoBlowup.Modes.classicalNeumann_congr
#print axioms ThermoBlowup.Modes.phiU_of_nonneg
#print axioms ThermoBlowup.Modes.phiV_of_nonneg
#print axioms ThermoBlowup.Modes.ouRep_phi
#print axioms ThermoBlowup.Modes.column_classical
#print axioms ThermoBlowup.Modes.phi_eq_toX2
#print axioms ThermoBlowup.Modes.IsNamed.columns_classical
#print axioms ThermoBlowup.Modes.toLpOU_eq_of_pos
#print axioms ThermoBlowup.Modes.toLpOU_sub_smul
#print axioms ThermoBlowup.Modes.toLpOU_smul'
#print axioms ThermoBlowup.Modes.readIn_sub_smul
#print axioms ThermoBlowup.Modes.artOp_phi
#print axioms ThermoBlowup.Modes.IsNamed.columns_transfer
#print axioms ThermoBlowup.Modes.IsNamed.uc8_trick_column
-- ModesLaplace: Lemma uc8:laplace for a named profile family
#print axioms ThermoBlowup.Modes.art_resolvent_split
#print axioms ThermoBlowup.Modes.laplace_package
#print axioms ThermoBlowup.Modes.causal_exponential
#print axioms ThermoBlowup.Modes.integrable_fourier
#print axioms ThermoBlowup.Modes.art_isSectorial
#print axioms ThermoBlowup.Modes.projMode_eq_rieszP
#print axioms ThermoBlowup.Modes.IsNamed.art_facts
#print axioms ThermoBlowup.Modes.IsNamed.uc8_laplace
-- DynInitialScale: Lemma fimiv7:initial along the chart
#print axioms ThermoBlowup.DynCold.chart_eps_facts
#print axioms ThermoBlowup.DynCold.factorJ_spec
#print axioms ThermoBlowup.DynCold.fimiv7_initial_chart
-- DynCutPrepared: Lemma fimiv7:cutprepared along the chart
#print axioms ThermoBlowup.DynCold.fuel_grad_le_cubic
#print axioms ThermoBlowup.DynCold.far_reference_fuel
#print axioms ThermoBlowup.DynCold.cutresU_annulus_cubic
#print axioms ThermoBlowup.DynCold.cutres_fuel_cubic_chart
#print axioms ThermoBlowup.DynCold.Xi_ge_scale
#print axioms ThermoBlowup.DynCold.fimiv7_cutprepared_chart
#print axioms ThermoBlowup.DynCold.fimiv7_cutprepared_bundled
-- FimiRawScale: Lemma fimiv7:rawX along the chart
#print axioms ThermoBlowup.CentralCol.norm_refCol_le
#print axioms ThermoBlowup.CentralCol.fimiv7_rawX_chart
-- RegInclusion: inclusions between the Gaussian spaces, intertwined Riesz projections
#print axioms ThermoBlowup.inclCLM_apply
#print axioms ThermoBlowup.incl_toLp
#print axioms ThermoBlowup.ouGen_sub''
#print axioms ThermoBlowup.dilOp_sub''
#print axioms ThermoBlowup.inclOK_classical
#print axioms ThermoBlowup.InclOK.add
#print axioms ThermoBlowup.InclOK.smul
#print axioms ThermoBlowup.inclOK_zero
#print axioms ThermoBlowup.incl_ouDomain
#print axioms ThermoBlowup.resolvent_intertwine
#print axioms ThermoBlowup.rieszP_intertwine
-- RegRealizations: the realizations of L_beta on two Gaussian spaces
#print axioms ThermoBlowup.incl2_apply
#print axioms ThermoBlowup.inclCLM_mult
#print axioms ThermoBlowup.inclCLM_multOfBcf
#print axioms ThermoBlowup.incl2_mem
#print axioms ThermoBlowup.dilProd_incl2
#print axioms ThermoBlowup.coupledLin_incl2
#print axioms ThermoBlowup.physMultPert_incl2
#print axioms ThermoBlowup.coupledLin_change
#print axioms ThermoBlowup.realization_up
#print axioms ThermoBlowup.realization_down
-- RegBranches: the fixed-space realizations of the constructed family, C1 Riesz branches
#print axioms ThermoBlowup.Reg.contDiffAt_one_of_eventually
#print axioms ThermoBlowup.Reg.eventually_of_contDiffAt_one
#print axioms ThermoBlowup.Reg.eventually_compact_res
#print axioms ThermoBlowup.Reg.not_eigen_of_mem_res
#print axioms ThermoBlowup.Reg.fixedOp_self
#print axioms ThermoBlowup.Reg.fixedOp_C1
#print axioms ThermoBlowup.Reg.exists_dom_branch
-- RegColumns: the columns of a named profile family on the fixed space
#print axioms ThermoBlowup.Reg.prof_values
#print axioms ThermoBlowup.Reg.fixedOp_up
#print axioms ThermoBlowup.Reg.fixedOp_down
#print axioms ThermoBlowup.Reg.eq_toX2_of_rep
#print axioms ThermoBlowup.Reg.star_of_real
#print axioms ThermoBlowup.Reg.rep_columns
#print axioms ThermoBlowup.Modes.IsNamed.columns_fixed
#print axioms ThermoBlowup.Reg.riesz_five
-- RegSpectrum: C1 eigenvalues of the named family, local spectrum
#print axioms ThermoBlowup.Reg.modeRank_inj
#print axioms ThermoBlowup.Reg.modeRank_le
#print axioms ThermoBlowup.Reg.Increasing.lt_of_rank
#print axioms ThermoBlowup.Reg.Increasing.rank_of_lt
#print axioms ThermoBlowup.Reg.Increasing.injective
#print axioms ThermoBlowup.Reg.ordered_match
#print axioms ThermoBlowup.Reg.SpectrumAt.increasing
#print axioms ThermoBlowup.Reg.eig_bounds
#print axioms ThermoBlowup.Reg.exists_radius
#print axioms ThermoBlowup.Reg.dist_ofReal'
#print axioms ThermoBlowup.Modes.IsNamed.local_spectrum
-- RegProjections: C1 Riesz projections on the fixed space
#print axioms ThermoBlowup.Reg.SameFn.symm
#print axioms ThermoBlowup.Reg.SameFn.trans
#print axioms ThermoBlowup.Reg.SameFn.eq
#print axioms ThermoBlowup.Reg.sameFn_refl
#print axioms ThermoBlowup.Reg.sameFn_incl2
#print axioms ThermoBlowup.Reg.SameFn.incl2_eq
#print axioms ThermoBlowup.Reg.SameFn.smul
#print axioms ThermoBlowup.Reg.SameFn.add
#print axioms ThermoBlowup.Reg.sameFn_toX2
#print axioms ThermoBlowup.Reg.finrank_of_row
#print axioms ThermoBlowup.Modes.IsNamed.local_projections
-- RegBounds: uniform linear bounds for the columns of the named family
#print axioms ThermoBlowup.Reg.flux_poly_bound_unif
#print axioms ThermoBlowup.Reg.eigen_deriv_unif
#print axioms ThermoBlowup.Reg.pin_frame
#print axioms ThermoBlowup.Modes.IsNamed.mode_bounds
-- RegProfile: the profile functions, jointly C1 in the parameter
#print axioms ThermoBlowup.Reg.toLpOU_C1
#print axioms ThermoBlowup.Reg.JointC1.mono
#print axioms ThermoBlowup.Reg.jointC1_of_bcf
#print axioms ThermoBlowup.Reg.profile_joint
-- RegScaling: the scaling column as a C1 function of the parameter
#print axioms ThermoBlowup.Reg.fadot_poly
#print axioms ThermoBlowup.Reg.scale_locally_bounded
#print axioms ThermoBlowup.Reg.toLpOU_dot_C1
#print axioms ThermoBlowup.Reg.scaling_column_C1
-- RegPin: the pin as a C1 function of the parameter
#print axioms ThermoBlowup.Reg.resK_apply
#print axioms ThermoBlowup.Reg.resK_continuousAt
#print axioms ThermoBlowup.Reg.resK_C1
#print axioms ThermoBlowup.Reg.pinJ_apply
#print axioms ThermoBlowup.Reg.dens_C1
#print axioms ThermoBlowup.Reg.pinRaw_eq_pinJ
#print axioms ThermoBlowup.Reg.pin_family_C1
-- RegWeight: norms with a moving Gaussian weight
#print axioms ThermoBlowup.Reg.memLp_of_envelope
#print axioms ThermoBlowup.Reg.toLpOU_continuousAt
#print axioms ThermoBlowup.Reg.re_inner_toLpOU
#print axioms ThermoBlowup.Reg.hasDerivAt_pairing
#print axioms ThermoBlowup.Reg.gauss_weight_hasDerivAt
#print axioms ThermoBlowup.Reg.weighted_norm_C1
-- RegFunctionals: point values and the pin on the fixed space
#print axioms ThermoBlowup.Reg.psi_star
#print axioms ThermoBlowup.Reg.star_toX2
#print axioms ThermoBlowup.Reg.psi_toX2_real
#print axioms ThermoBlowup.Reg.norm_ouRep_le_graph
#print axioms ThermoBlowup.Reg.dom0EvU_apply
#print axioms ThermoBlowup.Reg.dom0EvV_apply
#print axioms ThermoBlowup.Reg.real_smul_hspace
#print axioms ThermoBlowup.Reg.pinDensity_C1
#print axioms ThermoBlowup.Reg.pinH_C1
-- RegKappa: the normalizing factors of the columns
#print axioms ThermoBlowup.Reg.memLp_poly
#print axioms ThermoBlowup.Reg.column_norm_lower
#print axioms ThermoBlowup.Reg.contDiffAt_clm_apply
#print axioms ThermoBlowup.Reg.contDiffAt_comp_const
#print axioms ThermoBlowup.Reg.ouRep_colIn
#print axioms ThermoBlowup.Reg.colIn_mem_dom
#print axioms ThermoBlowup.Reg.ouRep_smul_colIn
#print axioms ThermoBlowup.Reg.pinRawC_congr
#print axioms ThermoBlowup.Reg.pinH_colIn
#print axioms ThermoBlowup.Modes.IsNamed.kap_spec
-- RegSign: a globally consistent sign
#print axioms ThermoBlowup.Reg.sq_of_sign
#print axioms ThermoBlowup.Reg.sign_mul
#print axioms ThermoBlowup.Reg.GoodAt.mul_eq
#print axioms ThermoBlowup.Reg.GoodAt.congr
#print axioms ThermoBlowup.Reg.good_unique
#print axioms ThermoBlowup.Reg.exists_global_sign
#print axioms ThermoBlowup.Reg.kap_eq
#print axioms ThermoBlowup.Modes.IsNamed.sameFn_colIn
#print axioms ThermoBlowup.Modes.IsNamed.kap_cocycle
-- RegGauge: the C1 normalization of the five modes
#print axioms ThermoBlowup.Reg.contDiffAt_const_comp
#print axioms ThermoBlowup.Reg.contDiffAt_ofReal_smul
#print axioms ThermoBlowup.Reg.hilbSq_pos
#print axioms ThermoBlowup.Modes.IsNamed.smooth_gauge
-- RegFamily: Lemma rc9:reg for the constructed family
#print axioms ThermoBlowup.Reg.ouRepD_smul_colIn
#print axioms ThermoBlowup.Reg.scalars_C1
#print axioms ThermoBlowup.Reg.pinJoint_C1
#print axioms ThermoBlowup.Modes.IsNamed.rc9_reg_family
#print axioms ThermoBlowup.Modes.IsNamed.rc9_reg
-- ExactModes: parameter derivatives of the C1 normalized modes, reduced resolvents
#print axioms ThermoBlowup.Exact.hasDerivAt_clm_apply
#print axioms ThermoBlowup.Exact.hasDerivAt_clm_const
#print axioms ThermoBlowup.Exact.hasDerivAt_ofReal_smul
#print axioms ThermoBlowup.Exact.opDom_apply
#print axioms ThermoBlowup.Exact.opDom_self
#print axioms ThermoBlowup.Exact.opDom_C1
#print axioms ThermoBlowup.Exact.exists_smoothModes
#print axioms ThermoBlowup.Exact.SmoothModes.phi_eq
#print axioms ThermoBlowup.Exact.SmoothModes.psi_eq
#print axioms ThermoBlowup.Exact.SmoothModes.psi_phi
#print axioms ThermoBlowup.Exact.SmoothModes.phi_ne_zero'
#print axioms ThermoBlowup.Exact.SmoothModes.op_phi
#print axioms ThermoBlowup.Exact.SmoothModes.psi_op
#print axioms ThermoBlowup.Exact.SmoothModes.hasDerivAt_Φ
#print axioms ThermoBlowup.Exact.SmoothModes.hasDerivAt_Ψ
#print axioms ThermoBlowup.Exact.SmoothModes.hasDerivAt_lam
#print axioms ThermoBlowup.Exact.SmoothModes.biorth_dot
#print axioms ThermoBlowup.Exact.SmoothModes.eig_dot
#print axioms ThermoBlowup.Exact.disc_sub
#print axioms ThermoBlowup.Exact.sphere_sub
#print axioms ThermoBlowup.Exact.redS_eq
#print axioms ThermoBlowup.Exact.redSD_incl
#print axioms ThermoBlowup.Exact.redS_zero
#print axioms ThermoBlowup.Exact.SmoothModes.deriv_formulas
-- ExactField: the augmented field as a differentiable curve in every Gaussian space
#print axioms ThermoBlowup.Exact.mapsFst
#print axioms ThermoBlowup.Exact.JC1.add
#print axioms ThermoBlowup.Exact.JC1.sub
#print axioms ThermoBlowup.Exact.JC1.mul
#print axioms ThermoBlowup.Exact.JC1.time
#print axioms ThermoBlowup.Exact.JC1.param
#print axioms ThermoBlowup.Exact.JC1.phys
#print axioms ThermoBlowup.Exact.JC1.cut
#print axioms ThermoBlowup.Exact.JC1.curve
#print axioms ThermoBlowup.Exact.chart_scalars_C1
#print axioms ThermoBlowup.Exact.cutoff_far
#print axioms ThermoBlowup.Exact.cut_field_JC1
#print axioms ThermoBlowup.Exact.toX2_add_smul
#print axioms ThermoBlowup.Exact.memLp_slice
#print axioms ThermoBlowup.Exact.JC1.memLp
#print axioms ThermoBlowup.Exact.hasDerivAt_toX2
#print axioms ThermoBlowup.Exact.memLp_add_mul
#print axioms ThermoBlowup.Exact.refFa_memLp
#print axioms ThermoBlowup.Exact.aug_field_curve
-- ExactEvolution: the evolution of the augmented field in the Gaussian space of the chart
#print axioms ThermoBlowup.Exact.prof_eval
#print axioms ThermoBlowup.Exact.ClassicalNeumann.deriv_eq
#print axioms ThermoBlowup.Exact.linOp_classical
#print axioms ThermoBlowup.Exact.ClassicalNeumann.congr
#print axioms ThermoBlowup.Exact.ClassicalNeumann.add_mul
#print axioms ThermoBlowup.Exact.classicalNeumann_of_even
#print axioms ThermoBlowup.Exact.prof_contDiff
#print axioms ThermoBlowup.Exact.refFa_classical
#print axioms ThermoBlowup.Exact.cut_classical
#print axioms ThermoBlowup.Exact.aug_classical
#print axioms ThermoBlowup.Exact.aug_field_evolution
-- ExactModal: the modal coefficients and the projected field along the chart
#print axioms ThermoBlowup.Exact.aug_memLp
#print axioms ThermoBlowup.Exact.ChartOK.large
#print axioms ThermoBlowup.Exact.ChartOK.mono
#print axioms ThermoBlowup.Exact.ChartOK.contβ
#print axioms ThermoBlowup.Exact.SmoothModes.coef_eq
#print axioms ThermoBlowup.Exact.SmoothModes.coef_deriv
#print axioms ThermoBlowup.Exact.SmoothModes.projComp_eq
#print axioms ThermoBlowup.Exact.SmoothModes.rem_eq
#print axioms ThermoBlowup.Exact.SmoothModes.rem_evolution
-- ExactProjected: Lemma fimiv7:projected for the constructed family
#print axioms ThermoBlowup.Exact.chart_eps_cont
#print axioms ThermoBlowup.Exact.pin_linear
#print axioms ThermoBlowup.Exact.artOp_of_central_zero
#print axioms ThermoBlowup.Exact.rem_contOn
#print axioms ThermoBlowup.Exact.fimiv7_projected_family
-- ExactUnstable: exact equations of the unstable coordinates
#print axioms ThermoBlowup.Exact.unstable_ne_central
#print axioms ThermoBlowup.Exact.SmoothModes.psi_Hnat
#print axioms ThermoBlowup.Exact.SmoothModes.unst_deriv
#print axioms ThermoBlowup.Exact.opDot_apply
#print axioms ThermoBlowup.Exact.zeta_ode_family
#print axioms ThermoBlowup.Exact.SmoothModes.kapConn_indep
#print axioms ThermoBlowup.Exact.frameCoord_eq
#print axioms ThermoBlowup.Exact.frame_ode_family
#print axioms ThermoBlowup.Exact.fast_ode_family
-- ExactPplus: the unstable part of the augmented state and its norms
#print axioms ThermoBlowup.Exact.pinH_eq_pinX
#print axioms ThermoBlowup.Exact.pinCoeff_eq
#print axioms ThermoBlowup.Exact.SmoothModes.cPin_eq
#print axioms ThermoBlowup.Exact.SmoothModes.kA_eq
#print axioms ThermoBlowup.Exact.SmoothModes.PhiA_eq
#print axioms ThermoBlowup.Exact.SmoothModes.projUnstable_eq
#print axioms ThermoBlowup.Exact.y0C2_smul_le
#print axioms ThermoBlowup.Exact.pplus_frame
#print axioms ThermoBlowup.Exact.pplus_fast
#print axioms ThermoBlowup.Exact.pplus_family
-- ExactEnvelope: locally uniform envelopes of the profile, the scaling column and the augmented field
#print axioms ThermoBlowup.Exact.norm_toLpOU_le_env
#print axioms ThermoBlowup.Exact.norm_toX2_le_env
#print axioms ThermoBlowup.Exact.prof_env
#print axioms ThermoBlowup.Exact.amul
#print axioms ThermoBlowup.Exact.column_poly
#print axioms ThermoBlowup.Exact.Fa_env
#print axioms ThermoBlowup.Exact.cut_two_derivs
#print axioms ThermoBlowup.Exact.bdd_near
#print axioms ThermoBlowup.Exact.cut_space_cont
#print axioms ThermoBlowup.Exact.aug_env
-- ExactFrozen: the output-frozen equation along the chart
#print axioms ThermoBlowup.Exact.voc_bdd
#print axioms ThermoBlowup.Exact.incl2_toX2
#print axioms ThermoBlowup.Exact.toX2_mem_dom
#print axioms ThermoBlowup.Exact.incl2_toX2_classical
#print axioms ThermoBlowup.Exact.pinH_toX2
#print axioms ThermoBlowup.Exact.rem_classical
#print axioms ThermoBlowup.Exact.rem_deriv_up
#print axioms ThermoBlowup.Exact.projCentral_mem
#print axioms ThermoBlowup.Exact.artOp_eq
#print axioms ThermoBlowup.Exact.curve_deriv
#print axioms ThermoBlowup.Exact.frozen_algebra
#print axioms ThermoBlowup.Exact.refCol_up
#print axioms ThermoBlowup.Exact.factorJ_deriv
#print axioms ThermoBlowup.Exact.ell_eq_pinH
#print axioms ThermoBlowup.Exact.frozen_equation
-- ExactSplit: the forward representation (fimiv7:split) along the chart
#print axioms ThermoBlowup.Exact.bdd_of_locally
#print axioms ThermoBlowup.Exact.linOp_env
#print axioms ThermoBlowup.Exact.LocB.mono
#print axioms ThermoBlowup.Exact.LocB.congr
#print axioms ThermoBlowup.Exact.LocB.sub
#print axioms ThermoBlowup.Exact.LocB.smul
#print axioms ThermoBlowup.Exact.bdd_nhds
#print axioms ThermoBlowup.Exact.fcol_local
#print axioms ThermoBlowup.Exact.aug_local
#print axioms ThermoBlowup.Exact.col_locB
#print axioms ThermoBlowup.Exact.rem_local
#print axioms ThermoBlowup.Exact.cenOp_eq
#print axioms ThermoBlowup.Exact.augLin_bound
#print axioms ThermoBlowup.Exact.state_local
#print axioms ThermoBlowup.Exact.refA_mono_large
#print axioms ThermoBlowup.Exact.projStable_comm
#print axioms ThermoBlowup.Exact.five_split
#print axioms ThermoBlowup.Exact.SmoothModes.frozenForce_eq
#print axioms ThermoBlowup.Exact.state_unstable
#print axioms ThermoBlowup.Exact.split_core
#print axioms ThermoBlowup.Exact.split_family
-- ReactDot: the dotted reaction multipliers with the maximum scale made explicit
#print axioms ThermoBlowup.react_dot_family
-- ExactGaugeDeriv: the derivative of the Hilbert normalization of the weak and fast modes
#print axioms ThermoBlowup.Exact.abs_exp_sub_exp_le
#print axioms ThermoBlowup.Exact.weight_deriv
#print axioms ThermoBlowup.Exact.sq_int
#print axioms ThermoBlowup.Exact.norm_hip_le
#print axioms ThermoBlowup.Exact.SmoothModes.norm_deriv
#print axioms ThermoBlowup.Exact.hip_add_smul
#print axioms ThermoBlowup.Exact.SmoothModes.gam_formula
-- ExactFastRow: the contour of the fast eigenvalue, the row and the reduced resolvent of the fast mode
#print axioms ThermoBlowup.Exact.cauchyRes_indep
#print axioms ThermoBlowup.Exact.fast_contour_family
#print axioms ThermoBlowup.Exact.finrank_mode
#print axioms ThermoBlowup.Exact.fast_row_family
-- ExactFastGraph: the graph bound of the dilation and the bound of the differentiated operator
#print axioms ThermoBlowup.Exact.mult_op_le
#print axioms ThermoBlowup.Exact.multOfBcf_le
#print axioms ThermoBlowup.Exact.dil_graph
#print axioms ThermoBlowup.Exact.opDot_bound_family
#print axioms ThermoBlowup.Exact.xnorm_bound
#print axioms ThermoBlowup.Exact.linOp_mult_bounds
#print axioms ThermoBlowup.Exact.dil_family
-- ExactFast: the fast eigenpair in the Hilbert normalization (uc8:fast)
#print axioms ThermoBlowup.Exact.toLpOU_le_weighted
#print axioms ThermoBlowup.Exact.SmoothModes.phi_normalized
#print axioms ThermoBlowup.Exact.fast_xnorm_family
#print axioms ThermoBlowup.Exact.dot_arith
#print axioms ThermoBlowup.Exact.uc8_fast_family
-- AmpNumerator: the amplitude row numerators with the row pinned
#print axioms ThermoBlowup.Wave2.amp_numerator_pinned_family
-- AmpDiagPinned: the core-normalized amplitude branch with the branch pinned
#print axioms ThermoBlowup.Wave2.amp_cold_pinned_family
#print axioms ThermoBlowup.Wave2.amp_diag_pinned_family
-- CentralDots: the differentiated operator on the central modes of every realization
#print axioms ThermoBlowup.Exact.weak_match
#print axioms ThermoBlowup.Exact.amp_match
#print axioms ThermoBlowup.Exact.add_one_pow_le
#print axioms ThermoBlowup.Exact.central_basic
#print axioms ThermoBlowup.Exact.raw_weak
#print axioms ThermoBlowup.Exact.raw_amp
#print axioms ThermoBlowup.Exact.central_left_family
#print axioms ThermoBlowup.Exact.opDot_smul_dom
#print axioms ThermoBlowup.Exact.central_num_family
#print axioms ThermoBlowup.Exact.struct_bound
#print axioms ThermoBlowup.Exact.red_arith
#print axioms ThermoBlowup.Exact.central_red_family
#print axioms ThermoBlowup.Exact.opDom_eq_of_profile
#print axioms ThermoBlowup.Exact.central_diag_family
-- ExactCentral: the exact central equations (uc8:centralODE)
#print axioms ThermoBlowup.Exact.redS_central
#print axioms ThermoBlowup.Exact.pow_dom
#print axioms ThermoBlowup.Exact.central_common
#print axioms ThermoBlowup.Exact.CentralBounds.row_red
#print axioms ThermoBlowup.Exact.CentralBounds.red_dot
#print axioms ThermoBlowup.Exact.SmoothModes.eval_phiDot_amp
#print axioms ThermoBlowup.Exact.weak_factor
#print axioms ThermoBlowup.Exact.central_dot_family
#print axioms ThermoBlowup.Exact.uc8_centralODE_family
-- HalfDisc: the maximum principle on a half disc for a resolvent with two simple poles
#print axioms ThermoBlowup.HalfDisc.isOpen_hd
#print axioms ThermoBlowup.HalfDisc.closure_hd_subset
#print axioms ThermoBlowup.HalfDisc.frontier_hd_subset
#print axioms ThermoBlowup.HalfDisc.subset_closure_hd
#print axioms ThermoBlowup.HalfDisc.halfDisc_max
#print axioms ThermoBlowup.HalfDisc.functional_dom
#print axioms ThermoBlowup.HalfDisc.SimplePole.sphere_sub
#print axioms ThermoBlowup.HalfDisc.observed_pole
#print axioms ThermoBlowup.HalfDisc.reducedRes_halfDisc
-- BurnFrame: the burning resolvent on the boundary of the half disc and about the frame eigenvalues
#print axioms ThermoBlowup.HalfDisc.burnSource_congr_profile
#print axioms ThermoBlowup.HalfDisc.reducedRes_congr
#print axioms ThermoBlowup.HalfDisc.y0Norm_mono_width
#print axioms ThermoBlowup.HalfDisc.burn_frontier_family
#print axioms ThermoBlowup.HalfDisc.reducedRes_mem
#print axioms ThermoBlowup.HalfDisc.obs_principle
#print axioms ThermoBlowup.HalfDisc.obs_halfDisc
#print axioms ThermoBlowup.HalfDisc.obs_contour
#print axioms ThermoBlowup.HalfDisc.simplePole_of_circ
#print axioms ThermoBlowup.HalfDisc.frame_poles_family
#print axioms ThermoBlowup.HalfDisc.burn_circle_family
-- ReducedFrame: Proposition uc8:Sj: the reduced resolvents at the frame roots
#print axioms ThermoBlowup.HalfDisc.burn_central_family
#print axioms ThermoBlowup.HalfDisc.kernel_centre
#print axioms ThermoBlowup.HalfDisc.burn_reduced_family
#print axioms ThermoBlowup.HalfDisc.prepared_circle_family
#print axioms ThermoBlowup.HalfDisc.prepared_reduced_family
#print axioms ThermoBlowup.HalfDisc.pinObs_nonneg
#print axioms ThermoBlowup.HalfDisc.pinX_add'
#print axioms ThermoBlowup.HalfDisc.pinObs_add_le
#print axioms ThermoBlowup.HalfDisc.pinObs_smul
#print axioms ThermoBlowup.HalfDisc.y0_pinProj_le
#print axioms ThermoBlowup.HalfDisc.mode_circle
#print axioms ThermoBlowup.HalfDisc.red_phi
#print axioms ThermoBlowup.HalfDisc.central_apply
#print axioms ThermoBlowup.HalfDisc.rpow_le_natPow
#print axioms ThermoBlowup.HalfDisc.mode_mul_central
#print axioms ThermoBlowup.HalfDisc.art_limit
#print axioms ThermoBlowup.HalfDisc.Sj_core
#print axioms ThermoBlowup.HalfDisc.uc8_Sj_family
-- ReactPinned: Lemma uc8:hY with the maximum scale made explicit
#print axioms ThermoBlowup.hY_regions_pinned
#print axioms ThermoBlowup.hY_pinned
-- EnergyDomain: the weighted energy estimate (uc8:Dbound) on the domain of the operator
#print axioms ThermoBlowup.EnergyDom.cutC_contDiff
#print axioms ThermoBlowup.EnergyDom.cutC_one
#print axioms ThermoBlowup.EnergyDom.cutC_zero
#print axioms ThermoBlowup.EnergyDom.cutC_mem
#print axioms ThermoBlowup.EnergyDom.cutC_deriv
#print axioms ThermoBlowup.EnergyDom.cutC_deriv_contDiff
#print axioms ThermoBlowup.EnergyDom.cutC_deriv2
#print axioms ThermoBlowup.EnergyDom.cutC_deriv_cont
#print axioms ThermoBlowup.EnergyDom.cutC_deriv2_cont
#print axioms ThermoBlowup.EnergyDom.cutC_deriv_zero
#print axioms ThermoBlowup.EnergyDom.cutC_bdd
#print axioms ThermoBlowup.EnergyDom.tendsto_cut
#print axioms ThermoBlowup.EnergyDom.setIntegral_mono_of_nonneg_of_le'
#print axioms ThermoBlowup.EnergyDom.polyGrowth_of_support
#print axioms ThermoBlowup.EnergyDom.cut_comm_bound
#print axioms ThermoBlowup.EnergyDom.energy_dom_real
#print axioms ThermoBlowup.EnergyDom.norm_sq_int
#print axioms ThermoBlowup.EnergyDom.sqrt_int_le
#print axioms ThermoBlowup.EnergyDom.int_dom
#print axioms ThermoBlowup.EnergyDom.norm_mul_split
#print axioms ThermoBlowup.EnergyDom.dom_dbound_at
#print axioms ThermoBlowup.EnergyDom.uc8_energy_pinned
-- ExactReact: the structure of the differentiated operator and its reaction density on the domain
#print axioms ThermoBlowup.Exact.opDot_split_family
#print axioms ThermoBlowup.Exact.strip_transfer
#print axioms ThermoBlowup.Exact.max_scale_facts
#print axioms ThermoBlowup.Exact.sqrt_sqrt_eq
#print axioms ThermoBlowup.Exact.react_density_family
-- ExactFaDot: the parameter derivative of the operator on the scaling column, (uc8:LdotFa)
#print axioms ThermoBlowup.Exact.graph_cont
#print axioms ThermoBlowup.Exact.weak_deriv
#print axioms ThermoBlowup.Exact.F0_pt_family
#print axioms ThermoBlowup.Exact.JointC1.slices
#print axioms ThermoBlowup.Exact.F0_cont_family
#print axioms ThermoBlowup.Exact.F0_deriv_family
#print axioms ThermoBlowup.Exact.F0_memLp_family
#print axioms ThermoBlowup.Exact.norm_toLpOU_real
#print axioms ThermoBlowup.Exact.F0_norm_family
#print axioms ThermoBlowup.Exact.incl2_inj
#print axioms ThermoBlowup.Exact.incl2_refF0At
#print axioms ThermoBlowup.Exact.Fa_fixed_family
#print axioms ThermoBlowup.Exact.LdotFa_family
-- ExactDbound: the dilation estimate on the domain with the observation norm on the right
#print axioms ThermoBlowup.Exact.dom_dbound_family
-- ExactFrameDrift: the frame rows: sizes, burning residues, the pinned part of the reduced resolvent
#print axioms ThermoBlowup.Exact.wpoly_family
#print axioms ThermoBlowup.Exact.FaDot_norm_family
#print axioms ThermoBlowup.Exact.weighted_columns_family
#print axioms ThermoBlowup.Exact.augNorm_nonneg
#print axioms ThermoBlowup.Exact.frame_row_size_family
#print axioms ThermoBlowup.Exact.frame_burn_residue_family
#print axioms ThermoBlowup.Exact.WB.sub
#print axioms ThermoBlowup.Exact.WB.smul
#print axioms ThermoBlowup.Exact.WB.congr
#print axioms ThermoBlowup.Exact.rep_sub
#print axioms ThermoBlowup.Exact.rep_smul
#print axioms ThermoBlowup.Exact.toLpOU_ae
#print axioms ThermoBlowup.Exact.norm_le_wt
#print axioms ThermoBlowup.Exact.memLp_of_wt
#print axioms ThermoBlowup.Exact.drift_arith
#print axioms ThermoBlowup.Exact.frame_drift_family
-- ExactFrameRow: Proposition uc8:E3frame
#print axioms ThermoBlowup.Exact.frame_arith
#print axioms ThermoBlowup.Exact.frame_row_deriv_family
#print axioms ThermoBlowup.Exact.augNorm_gauge
#print axioms ThermoBlowup.Exact.uc8_E3frame_family
-- ExactKappa: the connection coefficients of the frame modes: the two terms of Lemma uc8:kappa
#print axioms ThermoBlowup.Exact.ellDot_bound_family
#print axioms ThermoBlowup.Exact.pinH_eq_pinX_form
#print axioms ThermoBlowup.Exact.preparedLow_fst
#print axioms ThermoBlowup.Exact.frame_prepared_family
#print axioms ThermoBlowup.Exact.red_split
#print axioms ThermoBlowup.Exact.kappa_bound_family
-- SignFlip: sign changes of the weak and the fast column of a profile family
#print axioms ThermoBlowup.Dyn.IsSign.sq
#print axioms ThermoBlowup.Dyn.IsSign.abs
#print axioms ThermoBlowup.Dyn.IsSign.sqC
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_eig
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_rad
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_centralRad
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_phi
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_psi
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_projCentral
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_projComp
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_artOp
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_augLinOp
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_augSemigroup
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_ellCLM
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_resB
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_rep
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_phiU
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_phiV
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_pinCoeff
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_chiU
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_chiV
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_psiFn
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_kMode
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_sigmaRow
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_sigmaFn
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_deltaG
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_PhiAug
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_PsiAug
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_Psi_smul_Phi
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_projUnstable
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_projStable
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_splitKernel
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_causalKernel
#print axioms ThermoBlowup.Dyn.FiveModeData.flip_modeRedInv
#print axioms ThermoBlowup.Dyn.ProfileFamily.flip_coupled
#print axioms ThermoBlowup.Dyn.ProfileFamily.flip_five
#print axioms ThermoBlowup.Dyn.ProfileFamily.restrict_five
-- FinalFamily: the final profile family: the interface FinalData
#print axioms ThermoBlowup.Dyn.Final.signed_eig
#print axioms ThermoBlowup.Dyn.Final.signed_rad
#print axioms ThermoBlowup.Dyn.Final.signed_centralRad
#print axioms ThermoBlowup.Dyn.Final.FinalData.PF_eq
#print axioms ThermoBlowup.Dyn.Final.FinalData.isNamed
#print axioms ThermoBlowup.Dyn.Final.FinalData.eig_eq
#print axioms ThermoBlowup.Dyn.Final.FinalData.rad_eq
#print axioms ThermoBlowup.Dyn.Final.FinalData.centralRad_eq
#print axioms ThermoBlowup.Dyn.Final.FinalData.lam_eq
#print axioms ThermoBlowup.Dyn.Final.FinalData.modes_g
#print axioms ThermoBlowup.Dyn.Final.FinalData.hν1
#print axioms ThermoBlowup.Dyn.Final.FinalData.hν2
#print axioms ThermoBlowup.Dyn.Final.FinalData.two_thirds_lt
-- FinalDom1: the temperature component dominates the weak and the fast column: the fast column
#print axioms ThermoBlowup.Dyn.Final.dom_abstract
#print axioms ThermoBlowup.Dyn.Final.toLpOU_le_of_abs_le
#print axioms ThermoBlowup.Dyn.Final.toLpOU_lin3
#print axioms ThermoBlowup.Dyn.Final.toLpOU_le_of_abs_le2
#print axioms ThermoBlowup.Dyn.Final.dom_ineq
#print axioms ThermoBlowup.Dyn.Final.fast_dom_arith
#print axioms ThermoBlowup.Dyn.Final.fast_dominated
-- FinalDom2: the temperature component dominates the weak and the fast column: the weak column
#print axioms ThermoBlowup.Dyn.Final.pocket_diff
#print axioms ThermoBlowup.Dyn.Final.pocket_mass
#print axioms ThermoBlowup.Dyn.Final.pocket_norm
#print axioms ThermoBlowup.Dyn.Final.refA_tendsto
#print axioms ThermoBlowup.Dyn.Final.refMu_le
#print axioms ThermoBlowup.Dyn.Final.weak_arith
#print axioms ThermoBlowup.Dyn.Final.weak_small
#print axioms ThermoBlowup.Dyn.Final.weak_dominated
-- FinalGauge: the weighted square norm of a C¹ family is C¹
#print axioms ThermoBlowup.Dyn.Final.gauss_dom
#print axioms ThermoBlowup.Dyn.Final.gauss_sq_C1
#print axioms ThermoBlowup.Dyn.Final.dom0EvV_le
#print axioms ThermoBlowup.Dyn.Final.gauge_C1
#print axioms ThermoBlowup.Dyn.Final.flip_isNamed
#print axioms ThermoBlowup.Dyn.Final.toLpOU_sign
#print axioms ThermoBlowup.Dyn.Final.flip_colIn
#print axioms ThermoBlowup.Dyn.Final.contDiffAt_smul_ofReal
#print axioms ThermoBlowup.Dyn.Final.exists_smooth_flip
-- FinalExists: existence of the final family
#print axioms ThermoBlowup.Dyn.Final.increasing_match
#print axioms ThermoBlowup.Dyn.Final.five'_match
#print axioms ThermoBlowup.Dyn.Final.five'_pin
#print axioms ThermoBlowup.Dyn.Final.exists_finalData
-- FinalCols1: the remainder columns of a named family: rc9:amp, rc9:frames, rc9:fastloc, rc9:fast, rc9:relfour
#print axioms ThermoBlowup.Dyn.Final.le_scale
#print axioms ThermoBlowup.Dyn.Final.deriv_even_zero
#print axioms ThermoBlowup.Dyn.Final.deriv_le_of_rep
#print axioms ThermoBlowup.Dyn.Final.refFa_even
#print axioms ThermoBlowup.Dyn.Final.phi_even
#print axioms ThermoBlowup.Dyn.Final.chi_even
#print axioms ThermoBlowup.Dyn.Final.chi_rep
#print axioms ThermoBlowup.Dyn.Final.phi_deriv
#print axioms ThermoBlowup.Dyn.Final.rep_facts
#print axioms ThermoBlowup.Dyn.Final.phi_ne_zero'
#print axioms ThermoBlowup.Dyn.Final.one_le_cutPoint
#print axioms ThermoBlowup.Dyn.Final.gwNu_nonneg
#print axioms ThermoBlowup.Dyn.Final.gw_nonneg'
#print axioms ThermoBlowup.Dyn.Final.sub_smul_rep
#print axioms ThermoBlowup.Dyn.Final.half_fast
#print axioms ThermoBlowup.Dyn.Final.rc9_amp_named
#print axioms ThermoBlowup.Dyn.Final.remainder_facts
#print axioms ThermoBlowup.Dyn.Final.frame_index
#print axioms ThermoBlowup.Dyn.Final.pinCoeff_frame
#print axioms ThermoBlowup.Dyn.Final.rc9_frames_named
#print axioms ThermoBlowup.Dyn.Final.two_rpow_le
#print axioms ThermoBlowup.Dyn.Final.rc9_fastloc_named
#print axioms ThermoBlowup.Dyn.Final.rc9_fast_named
#print axioms ThermoBlowup.Dyn.Final.rc9_relfour_named
-- FinalCols2: the columns of a named family: uc8:pinned, uc8:fastcol
#print axioms ThermoBlowup.Dyn.Final.x2Norm_le_of_rep
#print axioms ThermoBlowup.Dyn.Final.prep_of_low
#print axioms ThermoBlowup.Dyn.Final.y0Fn_eq
#print axioms ThermoBlowup.Dyn.Final.dil_rep
#print axioms ThermoBlowup.Dyn.Final.phi_facts
#print axioms ThermoBlowup.Dyn.Final.dil_cont
#print axioms ThermoBlowup.Dyn.Final.uc8_fastcol_named
#print axioms ThermoBlowup.Dyn.Final.cutPoint_nonneg
#print axioms ThermoBlowup.Dyn.Final.phi_class
#print axioms ThermoBlowup.Dyn.Final.cutPoint_le_of_eta
#print axioms ThermoBlowup.Dyn.Final.x2Norm_col
#print axioms ThermoBlowup.Dyn.Final.uc8_pinned_named
-- FinalReg: Lemma rc9:reg for a named family
#print axioms ThermoBlowup.Dyn.Final.hermFun_neg
#print axioms ThermoBlowup.Dyn.Final.ouRep_even
#print axioms ThermoBlowup.Dyn.Final.sameFn_ouRep
#print axioms ThermoBlowup.Dyn.Final.contDiffAt_comp_left
#print axioms ThermoBlowup.Dyn.Final.rc9_reg_named
-- FinalKappa: Lemma uc8:kappa for a named family
#print axioms ThermoBlowup.Dyn.Final.ouRepD_phi
#print axioms ThermoBlowup.Dyn.Final.rep_add'
#print axioms ThermoBlowup.Dyn.Final.eq_toLpOU
#print axioms ThermoBlowup.Dyn.Final.opDot_phi_named
#print axioms ThermoBlowup.Dyn.Final.uc8_kappa_smooth
#print axioms ThermoBlowup.Dyn.Final.uc8_kappa_named
-- EnergyEn12: the energy estimates (uc8:en1), (uc8:en2) without polynomial growth
#print axioms ThermoBlowup.EnergyDom.energy_dom_en12
-- EnergyApprox: approximation of the source: the energy estimates for all sources with (1 + x)g ∈ X²
#print axioms ThermoBlowup.EnergyDom.reLp_ae
#print axioms ThermoBlowup.EnergyDom.reSq_eq
#print axioms ThermoBlowup.EnergyDom.reSq_int
#print axioms ThermoBlowup.EnergyDom.reSq_nonneg
#print axioms ThermoBlowup.EnergyDom.continuous_reSq
#print axioms ThermoBlowup.EnergyDom.continuous_reReact
#print axioms ThermoBlowup.EnergyDom.reReact_eq
#print axioms ThermoBlowup.EnergyDom.cutMult_nonneg
#print axioms ThermoBlowup.EnergyDom.cutMult_int
#print axioms ThermoBlowup.EnergyDom.xLp_ae
#print axioms ThermoBlowup.EnergyDom.dom_energy_at
#print axioms ThermoBlowup.EnergyDom.xLp_sub
#print axioms ThermoBlowup.EnergyDom.dLp_sub
#print axioms ThermoBlowup.EnergyDom.norm_xLp_sq
#print axioms ThermoBlowup.EnergyDom.norm_dLp_sq
#print axioms ThermoBlowup.EnergyDom.tendsto_of_sq
#print axioms ThermoBlowup.EnergyDom.GraphTendsto.sq
#print axioms ThermoBlowup.EnergyDom.GraphTendsto.x
#print axioms ThermoBlowup.EnergyDom.GraphTendsto.d
#print axioms ThermoBlowup.EnergyDom.GraphTendsto.dil
#print axioms ThermoBlowup.EnergyDom.GraphTendsto.unif
#print axioms ThermoBlowup.EnergyDom.invMult_ae
#print axioms ThermoBlowup.EnergyDom.ratMult_ae
#print axioms ThermoBlowup.EnergyDom.exists_approx
-- EnergyL2: the energy estimates on the whole domain
#print axioms ThermoBlowup.EnergyDom.tendsto_reSq_add
#print axioms ThermoBlowup.EnergyDom.tendsto_reReact
#print axioms ThermoBlowup.EnergyDom.EnergyReal.limit
#print axioms ThermoBlowup.EnergyDom.EnergyClasses.limit
#print axioms ThermoBlowup.EnergyDom.dom_energy_L2
-- FinalQfreeAt: Proposition rc9:Qfree for a fixed profile of a named family
#print axioms ThermoBlowup.Dyn.Final.qualHypQ_named
#print axioms ThermoBlowup.Dyn.Final.half_star_ae
#print axioms ThermoBlowup.Dyn.Final.reDom_linOp
#print axioms ThermoBlowup.Dyn.Final.reDom_rep
#print axioms ThermoBlowup.Dyn.Final.real_classes
#print axioms ThermoBlowup.Dyn.Final.x2Norm_class
#print axioms ThermoBlowup.Dyn.Final.cut_move
#print axioms ThermoBlowup.Dyn.Final.le_stripSup
#print axioms ThermoBlowup.Dyn.Final.memLp_of_int
#print axioms ThermoBlowup.Dyn.Final.qfree_at
-- FinalQfree: Proposition rc9:Qfree for a named family
#print axioms ThermoBlowup.Dyn.Final.rc9_Qfree_named
-- FinalInst: the final family with its column statements in one window
#print axioms ThermoBlowup.Dyn.Final.final_columns
-- ActualK0 (Helper B, round 11): Named Banach Spaces, Resolvents, Artificial Operator, and Canonical Kernels
#print axioms ThermoBlowup.Actual.invFourierCont_eq_of_spec
#print axioms ThermoBlowup.Actual.exists_continuousOffZero_of_second_deriv_integrable
#print axioms ThermoBlowup.Actual.res_eq_of_isResolventOn
#print axioms ThermoBlowup.Actual.Uobs_eq_of_spec
#print axioms ThermoBlowup.Actual.PiCenY0_eq_of_spec
#print axioms ThermoBlowup.Actual.FD_eq_of_spec
-- ActualK1 (Helper B, round 11): Strip Ambient Burning Coverage and Actual Dilation Kernel (driftkernelv4:multiplier, driftkernelv4:theorem, driftkernelv4:commutator)
#print axioms ThermoBlowup.Actual.norm_mult_op_le_of_bound
#print axioms ThermoBlowup.Actual.driftkernelv4_multiplier_actual
#print axioms ThermoBlowup.Actual.driftkernelv4_theorem_actual
#print axioms ThermoBlowup.Actual.driftkernelv4_commutator_actual
-- ActualK10 (Helper B, round 11): All-Pair Frozen Convolutions and Modal Coefficient Differences (allpairv4:theorem, allpairv4:unnormalized, modalpairv4:theorem)
#print axioms ThermoBlowup.Actual.betaOfA_family_props
#print axioms ThermoBlowup.Actual.monomial_admissible_actual
#print axioms ThermoBlowup.Actual.aestronglyMeasurable_toLpOU_of_caratheodory
#print axioms ThermoBlowup.Actual.aestronglyMeasurable_pairToX2_of_caratheodory
#print axioms ThermoBlowup.Actual.measurable_Ici_of_left_open_cover
#print axioms ThermoBlowup.Actual.ouMeasure_le_of_le
#print axioms ThermoBlowup.Actual.profile_EF_sup_family
#print axioms ThermoBlowup.Actual.diffM_nearby_and_coarse_family
#print axioms ThermoBlowup.Actual.diffMS_diffMA_eq_op_diff_actual
#print axioms ThermoBlowup.Actual.allpairv4_theorem_actual
#print axioms ThermoBlowup.Actual.allpairv4_unnormalized_actual
#print axioms ThermoBlowup.Actual.modalpairv4_theorem_actual
-- ActualK2 (Helper B, round 11): Global Uobs/PiCenY0 & artificialv4:fullkernel
#print axioms ThermoBlowup.Actual.isInvFourierCont_pointwise_of_ae
#print axioms ThermoBlowup.Actual.isInvFourierCont_of_cont_off_zero
#print axioms ThermoBlowup.Actual.integrable_of_cont_and_inv_sq_tail
#print axioms ThermoBlowup.Actual.filtered_raw_to_canon
#print axioms ThermoBlowup.Actual.artificialv4_fullkernel_actual
-- ActualK3 (Helper B, round 11): Actual ↔ Canon Bridges, Central Modes, and Coarse Ordinary Bands (ordinarykernelv4:bands)
#print axioms ThermoBlowup.Actual.actual_prof_eq_canon_prof
#print axioms ThermoBlowup.Actual.actual_lin_eq_canon_L
#print axioms ThermoBlowup.Actual.actual_res_eq_canon_res
#print axioms ThermoBlowup.Actual.actual_PiCen_eq_canon_rieszC
#print axioms ThermoBlowup.Actual.norm_Fa_le_family
#print axioms ThermoBlowup.Actual.ordinarykernelv4_bands_uniform
#print axioms ThermoBlowup.Actual.ordinarykernelv4_bands_actual
-- ActualK4 (Helper B, round 11): Unconditional Ordinary, Field, and Ambient Frozen Kernels
#print axioms ThermoBlowup.Actual.holo_imag_d2_integrable_of_inv_sq
#print axioms ThermoBlowup.Actual.dyadic_three_quarter_canon
#print axioms ThermoBlowup.Actual.dyadic_half_canon
#print axioms ThermoBlowup.Actual.ordinarykernelv4_theorem_actual
#print axioms ThermoBlowup.Actual.ordinarykernelv4_field_actual
#print axioms ThermoBlowup.Actual.ambientkernelv4_theorem_actual
-- ActualK5 (Helper B, round 11): Unconditional Explicit Central Impulse (artificialv4:impulse)
#print axioms ThermoBlowup.Actual.artificialv4_impulse_actual
-- ActualK6 (Helper B, round 11): Outer Own-Pole Inverses, Burning Rows, and Complementary Physical Outer-Row Derivatives
#print axioms ThermoBlowup.Actual.fuel_formNormSq_le_of_resolvent_frame
#print axioms ThermoBlowup.Actual.burnOp_eq_canon_burnSource
#print axioms ThermoBlowup.Actual.norm_RownF_le_of_circle
#print axioms ThermoBlowup.Actual.outerrowsv4_static_actual
#print axioms ThermoBlowup.Actual.outerrowsv4_derivative_actual
-- ActualK6a (Helper B, round 11): Named Outer Own-Pole Inverses, Dilation Rows, and Local C¹ Outer Mode Families
#print axioms ThermoBlowup.Actual.outerrowsv4_C1_actual
-- ActualK7 (Helper B, round 11): the outer own-pole dilation, the uniform Gaussian moments, the diagonal connections and the full rows (outerdiagv4)
#print axioms ThermoBlowup.Actual.outerdiagv4_inverse_actual
#print axioms ThermoBlowup.Actual.outerdiagv4_moments_actual
#print axioms ThermoBlowup.Actual.outer_diag_theorem_bundle
#print axioms ThermoBlowup.Actual.outerdiagv4_theorem_actual
#print axioms ThermoBlowup.Actual.outerdiagv4_fullrows_actual
-- ActualK8 (Helper B, round 11): Nearby Transfer & Direct Filtering of Actual Physical Sources (mixedsourcev4:theorem, mixedsourcev4:unnormalized, mixedsourcev4:Mkernel)
#print axioms ThermoBlowup.Actual.family_prepared_and_full_uniform_Kg
#print axioms ThermoBlowup.Actual.all_own_envelopes_family
#print axioms ThermoBlowup.Actual.mixedsourcev4_theorem_actual
#print axioms ThermoBlowup.Actual.mixedsourcev4_unnormalized_actual
#print axioms ThermoBlowup.Actual.mixedsourcev4_Mkernel_actual
-- ActualK8a (Helper B, round 11): Geometric Physical Source Columns, Canonical GSpace Embedding, and Own Envelopes
#print axioms ThermoBlowup.Actual.measurable_ite_Ici_of_continuousOn
#print axioms ThermoBlowup.Actual.geom_own_envelopes_family
-- ActualK8b (Helper B, round 11): Generic Modal Sobolev, L², and OwnSourceEnvelope Builders
#print axioms ThermoBlowup.Actual.k8_modal_build_M
#print axioms ThermoBlowup.Actual.k8_exists_bump_witness
#print axioms ThermoBlowup.Actual.k8_transfer_src_pair
-- ActualK8c (Helper B, round 11): Canonical Modal Physical Source Columns & modal_own_envelopes_family
#print axioms ThermoBlowup.Actual.modal_own_envelopes_family
-- ActualK9 (Helper B, round 11): Conditional Boosted Observations of the Actual Filtered Kernels (depthobsv4:filtered)
#print axioms ThermoBlowup.Actual.depthobsv4_filtered_actual
-- Canon1 (Helper B, round 11): Canonical Named Objects and Uniqueness/Identification API (ThermoBlowup.Canon)
#print axioms ThermoBlowup.Canon.hilbNorm_pos_of_ne_zero
#print axioms ThermoBlowup.Canon.unique_real_unit_canonSign
#print axioms ThermoBlowup.Canon.exists_unique_real_unit_canonSign
#print axioms ThermoBlowup.Canon.Ps_eq_of_maximizer
#print axioms ThermoBlowup.Canon.isCanonProf_of_exists
#print axioms ThermoBlowup.Canon.coupledLin_eq_canonL
#print axioms ThermoBlowup.Canon.coupledOp_eq_canonL
#print axioms ThermoBlowup.Canon.seOp_eq_canonProf
#print axioms ThermoBlowup.Canon.y0Norm_eq_canonProf
#print axioms ThermoBlowup.Canon.burnSource_eq_canonProf
#print axioms ThermoBlowup.Canon.res_eq_of_isResolventOn
#print axioms ThermoBlowup.Canon.rieszP_eq_of_same_simple_eigen
#print axioms ThermoBlowup.Canon.real_eigen_eq_smul_canonUnitEigen
#print axioms ThermoBlowup.Canon.Rdom_eq_of_two_sided_inv
#print axioms ThermoBlowup.Canon.pinDom_eq_pin_of_ouRep_eq
#print axioms ThermoBlowup.Canon.evalU0_of_rank_one_riesz
#print axioms ThermoBlowup.Canon.dual_row_eq_of_eigenrow
-- Canon2 (Helper B, round 11): Canonical Static Headline Theorems (ampparamv4:lambda, geompairv4:theorem)
#print axioms ThermoBlowup.Canon.ampparamv4_lambda_canon
#print axioms ThermoBlowup.Canon.geompairv4_theorem_canon
-- Canon2a (Helper B, round 11): Canonical Static Identification and First Two Static Headline Theorems
#print axioms ThermoBlowup.Canon.canon_central_static_family
#print axioms ThermoBlowup.Canon.actualLamA_and_rieszAN0_eq_family
#print axioms ThermoBlowup.Canon.centralspacev4_dilationnorm_canon
#print axioms ThermoBlowup.Canon.centralspacev4_ampdrift_canon
-- Canon2b (Helper B, round 11): Canonical Static Pinned Central Gain (centralpinv4:theorem)
#print axioms ThermoBlowup.Canon.centralpinv4_theorem_canon
-- Canon3 (Helper B, round 11): Canonical Fixed-Domain Operator Family (ampparamv4:domain)
#print axioms ThermoBlowup.Canon.reactionDerivOp_eq_of_ae
#print axioms ThermoBlowup.Canon.canon_Ldot_family
#print axioms ThermoBlowup.Canon.ampparamv4_domain_canon
-- Canon4 (Helper B, round 11): Canonical Riesz Rows and centralgraphv4:projections (Canon4.lean)
#print axioms ThermoBlowup.Canon.centralgraphv4_projections_canon
-- Canon4b (Helper B, round 11): Weak Gauge, Amplitude Diagonal, Rows, and Functional (Canon4b.lean)
#print axioms ThermoBlowup.Canon.weakgaugev4_theorem_canon
#print axioms ThermoBlowup.Canon.ampdiagv4_cold_canon
#print axioms ThermoBlowup.Canon.ampdiagv4_theorem_canon
#print axioms ThermoBlowup.Canon.centralgraphv4_rows_canon
#print axioms ThermoBlowup.Canon.ampparamv4_functional_canon
-- Canon5 (Helper B, round 11): Pin Modes, Geometric Pairing b, Gram Matrix G, and Row σ (Canon5.lean)
#print axioms ThermoBlowup.Canon.pinmodesv4_theorem_canon
#print axioms ThermoBlowup.Canon.pinmodesv4_b_canon
#print axioms ThermoBlowup.Canon.pinmodesv4_gram_canon
#print axioms ThermoBlowup.Canon.pinmodesv4_sigma_canon
-- Canon6 (Helper B, round 11): Lemma centralenvv4:forcing, Theorems centralenvv4:hot, centralenvv4:spatial, Corollary centralenvv4:prepared for the named objects
#print axioms ThermoBlowup.Canon.centralenvv4_forcing_canon
#print axioms ThermoBlowup.Canon.centralenvv4_hot_canon
#print axioms ThermoBlowup.Canon.centralenvv4_spatial_canon
#print axioms ThermoBlowup.Canon.centralenvv4_prepared_canon
-- Canon6b (Helper B, round 11): Theorem mixedreactv4:theorem for the named objects
#print axioms ThermoBlowup.Canon.mixedreactv4_theorem_canon
-- Canon6b1 (Helper B, round 11): Theorem mixedreactv4:theorem: the physical columns of one profile in the space of the other
#print axioms ThermoBlowup.Canon.embedDom_of_classicalNeumann
#print axioms ThermoBlowup.Canon.classicalNeumann_of_real_forced_ode
#print axioms ThermoBlowup.Canon.cold_sobolev_of_formNormSq
#print axioms ThermoBlowup.Canon.norm_in_s_of_t_and_hot
#print axioms ThermoBlowup.Canon.eigen_formNormSq_of_bundle
-- Canon7 (Helper B, round 11): Named Fuel Resolvent Drift-Source Lemma & Strengthened Track S Theorems
#print axioms ThermoBlowup.Canon.commonLin_eq_canon
#print axioms ThermoBlowup.Canon.fuelRes_eq_of_isResolventOn
#print axioms ThermoBlowup.Canon.driftsourcev4_fuel_canon
#print axioms ThermoBlowup.Canon.fasttransferv4_theorem_family'
#print axioms ThermoBlowup.Canon.frozenallv4_five_family'
-- DynPF1 (Helper B, round 11): Part (a): Canonical ProfileFamily Construction (DynPF1.lean)
#print axioms ThermoBlowup.Dyn.PF.rieszP_eq_of_ball_subset_no_eig
#print axioms ThermoBlowup.Dyn.PF.eigenvalue_eq_of_rank_one_range
#print axioms ThermoBlowup.Dyn.PF.eigenvalue_unique_of_rank_one_riesz
#print axioms ThermoBlowup.Dyn.PF.exists_real_eigen_of_coupledOp
#print axioms ThermoBlowup.Dyn.PF.ouRep_im_eq_zero_of_star_eq
#print axioms ThermoBlowup.Dyn.PF.refColAt_eq_canonFa
#print axioms ThermoBlowup.Dyn.PF.pinCLM_profW'_eq_canonPin
#print axioms ThermoBlowup.Dyn.PF.refColAt_eq_cnFa_of_steady
#print axioms ThermoBlowup.Dyn.PF.FiveModeData'.hsign_canon
#print axioms ThermoBlowup.Dyn.PF.nu_bounds_of_canonEpsStar
#print axioms ThermoBlowup.Dyn.PF.canonPF'_coupled_prof_eq
#print axioms ThermoBlowup.Dyn.PF.canonPF'_coupled_linOp_eq
#print axioms ThermoBlowup.Dyn.PF.canonPF'_coupled_res_eq
#print axioms ThermoBlowup.Dyn.PF.canonPF'_eig_eq_canon
#print axioms ThermoBlowup.Dyn.PF.canonPF'_phi_eq_canon
#print axioms ThermoBlowup.Dyn.PF.canonPF'_psi_eq_canon
#print axioms ThermoBlowup.Dyn.PF.canonPF'_PhiNat_eq_canon
#print axioms ThermoBlowup.Dyn.PF.canonPF'_riesz_eq_canon
#print axioms ThermoBlowup.Dyn.PF.canonPF'_ellNat_eq_canon
#print axioms ThermoBlowup.Dyn.PF.canonPF'_ellCLM_eq_canonPin
-- DynPF2 (Helper B, round 11): Part (c): Uniqueness & canonPF'-Forms of Counted Parts III–IV Theorems
#print axioms ThermoBlowup.Dyn.PF.star_eq_of_ouRep_im_eq_zero
#print axioms ThermoBlowup.Dyn.PF.pair_star_eq_of_ouRep_im_eq_zero
#print axioms ThermoBlowup.Dyn.PF.smul_im_eq_zero_of_star_eq
#print axioms ThermoBlowup.Dyn.PF.res_eq_of_isResolventOn
#print axioms ThermoBlowup.Dyn.PF.rieszP_eq_of_isResolventOn
#print axioms ThermoBlowup.Dyn.PF.cauchyRes_eq_of_isResolventOn
#print axioms ThermoBlowup.Dyn.PF.reducedRes_eq_of_isResolventOn
#print axioms ThermoBlowup.Dyn.PF.toY0C2_congr_full
#print axioms ThermoBlowup.Dyn.PF.ouRepD_smul_of_ouDomain
#print axioms ThermoBlowup.Dyn.PF.ouRepD_smul_nonneg_of_ouDomain
#print axioms ThermoBlowup.Dyn.PF.formNormSq_smul_of_ouDomain
#print axioms ThermoBlowup.Dyn.PF.FiveModeData'.rieszP_eq_of_enclosing_only
#print axioms ThermoBlowup.Dyn.PF.FiveModeData'.rieszP_eq_of_rank_one_enclosing
#print axioms ThermoBlowup.Dyn.PF.FiveModeData'.real_eigen_canon_unique
#print axioms ThermoBlowup.Dyn.PF.FiveModeData'.dual_row_unique_of_riesz
#print axioms ThermoBlowup.Dyn.PF.FiveModeData'.dual_row_unique_of_eigenrow
#print axioms ThermoBlowup.Dyn.PF.FiveModeData'.projCentral_eq_of_radius
#print axioms ThermoBlowup.Dyn.PF.FiveModeData.dual_row_unique_of_riesz
#print axioms ThermoBlowup.Dyn.PF.FiveModeData.dual_row_unique_of_eigenrow
#print axioms ThermoBlowup.Dyn.PF.poly_lt_canonPs_eventually
#print axioms ThermoBlowup.Dyn.PF.canonPF'_frozenall_five
#print axioms ThermoBlowup.Dyn.PF.canonPF'_frozenall_strip
#print axioms ThermoBlowup.Dyn.PF.canonPF'_frozenall_kernel
#print axioms ThermoBlowup.Dyn.PF.canonPF'_centralspace_local
#print axioms ThermoBlowup.Dyn.PF.canonPF'_centralspace_hot
#print axioms ThermoBlowup.Dyn.PF.canonPF'_centralspace_variation
#print axioms ThermoBlowup.Dyn.PF.canonPF'_prelow
#print axioms ThermoBlowup.Dyn.PF.canonPF'_filteredkernel
#print axioms ThermoBlowup.Dyn.PF.canonPF'_preinter_ambient
#print axioms ThermoBlowup.Dyn.PF.canonPF'_preinter_pin
#print axioms ThermoBlowup.Dyn.PF.canonPF'_preinter_sector
#print axioms ThermoBlowup.Dyn.PF.canonPF'_preinter_transition
-- DynPF3 (Helper B, round 11): Part (b1): ProfileHypH1_H9, CutsData, and IsPhysCutoff
#print axioms ThermoBlowup.Dyn.PF.canonPF'_profileHypH1_H9
-- DynPF4 (Helper B, round 11): Qualitative Growth (Q)/(Q') and ProfileMainsecBounds for canonPF'
#print axioms ThermoBlowup.Dyn.PF.deriv_poly_bound_of_ode
#print axioms ThermoBlowup.Dyn.PF.canonPF'_qualHypQ'
#print axioms ThermoBlowup.Dyn.PF.canonPF_qualHypQ'
#print axioms ThermoBlowup.Dyn.PF.canonPF'_qualHypQ
#print axioms ThermoBlowup.Dyn.PF.canonPF_qualHypQ
#print axioms ThermoBlowup.Dyn.PF.canonPF'_isMainsecBound'
#print axioms ThermoBlowup.Dyn.PF.canonPF'_profileMainsecBounds'
#print axioms ThermoBlowup.Dyn.PF.canonPF_isMainsecBound
#print axioms ThermoBlowup.Dyn.PF.canonPF_profileMainsecBounds
#print axioms ThermoBlowup.Dyn.PF.canonPF'_satisfies_hyp
#print axioms ThermoBlowup.Dyn.PF.canonPF_satisfies_hyp_of_framePin_ne_zero
-- DynPF5 (Helper B, round 11): Part (d): Discharging Dynamic-Track Need.* Predicates for canonPF
#print axioms ThermoBlowup.Dyn.PF.canonPF'_centralpinv4_theorem
#print axioms ThermoBlowup.Dyn.PF.canonPF_centralpinv4_theorem
#print axioms ThermoBlowup.Dyn.PF.canonPF_centralpinv4_theorem_all
#print axioms ThermoBlowup.Dyn.PF.canonPF_filteredprepv6_columns
#print axioms ThermoBlowup.Dyn.PF.canonPF_filteredprepv6_compatibility
#print axioms ThermoBlowup.Dyn.PF.canonPF_frozenallv4_five
#print axioms ThermoBlowup.Dyn.PF.canonPF_frozenallv4_eig_loc
#print axioms ThermoBlowup.Dyn.PF.canonPF_prelowv4_lambda2_asymp
#print axioms ThermoBlowup.Dyn.PF.canonPF_frozenallv4_kernel
#print axioms ThermoBlowup.Dyn.PF.boxAvgRight_eq_zero_of
#print axioms ThermoBlowup.Dyn.PF.boxAvgLeft_eq_zero_of
#print axioms ThermoBlowup.Dyn.PF.prepared_approx_of_isPrepFinite
#print axioms ThermoBlowup.Dyn.PF.y0Norm_le_of_tendsto
#print axioms ThermoBlowup.Dyn.PF.splitKernel_obs_eq_actual_of_fourier
#print axioms ThermoBlowup.Dyn.PF.canonPF_artificialv4_fullkernel
#print axioms ThermoBlowup.Dyn.PF.canonPF_uc8_trick
#print axioms ThermoBlowup.Dyn.PF.canonPF_uc8_laplace
#print axioms ThermoBlowup.Dyn.PF.canonPF_uc8_rawobs
#print axioms ThermoBlowup.Dyn.PF.canonPF_uc8_Sj
#print axioms ThermoBlowup.Dyn.PF.canonPF_prelowv4_circle_bounds_of_isPrepFinite
-- DynPF6 (Helper B, round 11): Part (d.2): Discharging DynVI_3, DynVIIA4, DynVIIC10, and DynV4
#print axioms ThermoBlowup.Dyn.PF.canonPF_centralpinv4_theorem_all_VI3
#print axioms ThermoBlowup.Dyn.PF.canonPF_filteredprepv6_pinned
#print axioms ThermoBlowup.Dyn.PF.canonPF_filteredprepv6_pinned_exists_cut
#print axioms ThermoBlowup.Dyn.PF.canonPF_filteredprepv6_rawreserve
#print axioms ThermoBlowup.Dyn.PF.canonPF_prelowv4_lambda2_asymp_VIIA4
#print axioms ThermoBlowup.Dyn.PF.canonPF_centralspacev4_hot_of_large_Kin
#print axioms ThermoBlowup.Dyn.PF.canonPF_fimiv7_P32_of_large_Kin
#print axioms ThermoBlowup.Dyn.PF.canonPF_originInputs
#print axioms ThermoBlowup.Dyn.PF.canonPF_evo_origin
#print axioms ThermoBlowup.Dyn.PF.aestronglyMeasurable_toLpOU_of_measurable
#print axioms ThermoBlowup.Dyn.PF.actual_fourier_bridge_of_canonPF
#print axioms ThermoBlowup.Dyn.PF.canonPF_allpairv4_burning_kernel
#print axioms ThermoBlowup.Dyn.PF.canonPF_reactbridgev5_convolution_gen
#print axioms ThermoBlowup.Dyn.PF.canonPF_reactbridgev5_convolution
-- DynPF7 (Helper B, round 11): Part (d.3): DynVIIA5, DynVIIA3, DynVI_5 Kernel Discharges & Track R/A Bridges
#print axioms ThermoBlowup.Dyn.PF.splitKernel_fst_eq_actual_of_fourier
#print axioms ThermoBlowup.Dyn.PF.canonPF_artificialv4_opnorm_kernel
#print axioms ThermoBlowup.Dyn.PF.canonPF_artificialv4_fullkernel_VIIA3_of_isPrepFinite
#print axioms ThermoBlowup.Dyn.PF.canonPF_allpairv4_kernel_VI5_of_isPrepFinite
#print axioms ThermoBlowup.Dyn.PF.canonPF'_pinmodesv4_sigma
#print axioms ThermoBlowup.Dyn.PF.canonPF'_centralenvv4_prepared
#print axioms ThermoBlowup.Dyn.PF.canonPF'_mixedreactv4
#print axioms ThermoBlowup.Dyn.PF.canonPF'_driftsourcev4_fuel
#print axioms ThermoBlowup.Dyn.PF.canonPF'_artificialv4_impulse
-- DynStmtR1 (Helper B, round 11): Standing dynamic context ChartCtx, interval-aware chart derivatives, and Lemma coldtrajv5:raw from ChartCtx
#print axioms ThermoBlowup.Dyn.ChartTraj.derivWithin_eq_of_subset
#print axioms ThermoBlowup.Dyn.ChartTraj.cVelOn_eq_of_subset
#print axioms ThermoBlowup.Dyn.ChartTraj.cVelOn_eq_cVel_of_mem_nhds
#print axioms ThermoBlowup.Dyn.ChartTraj.cutResUOn_eq_cutResU_of_mem_nhds
#print axioms ThermoBlowup.Dyn.ChartTraj.cutResVOn_eq_cutResV_of_mem_nhds
#print axioms ThermoBlowup.Dyn.ChartTraj.sourceGU_uOn_eq_of_mem_nhds
#print axioms ThermoBlowup.Dyn.ChartTraj.sourceGU_vOn_eq_of_mem_nhds
#print axioms ThermoBlowup.Dyn.ChartCtx.cVelWithin_eq_of_subset
#print axioms ThermoBlowup.Dyn.ChartCtx.τ_mem_Ioo_of_Ioc
#print axioms ThermoBlowup.Dyn.coldtraj_raw_of_chartCtx
-- DynStmtR2 (Helper B, round 11): Repaired dynamic statements for Part V
#print axioms ThermoBlowup.Dyn.coldtrajv5_scalarcut_statement'_imp
#print axioms ThermoBlowup.Dyn.hottempv5_initialdata_statement'_imp
-- DynStmtR3 (Helper B, round 11): Repaired cutoff residual / source definitions and Part VI statements
#print axioms ThermoBlowup.Dyn.filteredprepv6_nearby_statement_imp'
#print axioms ThermoBlowup.Dyn.filteredprepv6_compatibility_statement'_imp
-- DynStmtR4 (Helper B, round 11): Named modal/defect definitions and repaired fimiv7:* statements
#print axioms ThermoBlowup.Dyn.fimiv7_pinderivative_statement'_imp
#print axioms ThermoBlowup.Dyn.fimiv7_spectral_statement'_imp
#print axioms ThermoBlowup.Dyn.fimiv7_residues_statement_imp'
-- DynStmtR5 (Helper B, round 11): Audited & Repaired Statements for Part VIIB (uc8:* and ct17:causal)
#print axioms ThermoBlowup.Dyn.uc8_laplace_statement'_imp
#print axioms ThermoBlowup.Dyn.uc8_fast_statement'_imp
#print axioms ThermoBlowup.Dyn.uc8_trick_statement'_imp
#print axioms ThermoBlowup.Dyn.uc8_familylemma_statement'_imp
-- DynStmtR6 (Helper B, round 11): Audited & Repaired Statements for Part VIIC (rc9:* and evo:*)
#print axioms ThermoBlowup.Dyn.rc9_amp_statement_imp'
#print axioms ThermoBlowup.Dyn.rc9_negl_statement_imp'
#print axioms ThermoBlowup.Dyn.rc9_admissible_statement'_imp
#print axioms ThermoBlowup.Dyn.rc9_physical_statement'_imp
#print axioms ThermoBlowup.Dyn.rc9_reg_statement'_imp
-- DynStmtR7 (Helper B, round 11): Full Reduction to PaperResults, TheoremA, evo:vanishing, and Sharpness from the Repaired (Primed) Statements
#print axioms ThermoBlowup.Dyn.blowupFramework_of_statements'
#print axioms ThermoBlowup.Dyn.paperResults_of_partVII'
#print axioms ThermoBlowup.Dyn.theoremA_of_partVII'
#print axioms ThermoBlowup.Dyn.evo_vanishing_of_partVII'
#print axioms ThermoBlowup.Dyn.sharpness_of_partVII'
-- DynStmtR8 (Helper B, round 11): DynCold ↔ DynStmtR1–R7
#print axioms ThermoBlowup.Dyn.cutresv6_identity_from_dynCold
#print axioms ThermoBlowup.Dyn.coldtrajv5_depth_proved'
-- DynV1 (Helper B, round 11): Shared Part V profile, scale, smoothness, and chart-path lemmas
#print axioms ThermoBlowup.Dyn.V.contDiff_top_of_physODE
#print axioms ThermoBlowup.Dyn.V.one_lt_pExp_of_ge_two
#print axioms ThermoBlowup.Dyn.V.Theta_pos_of_pos
#print axioms ThermoBlowup.Dyn.V.B_pos_of_pos
-- DynV2 (Helper B, round 11): Unconditional Part V theorems
#print axioms ThermoBlowup.Dyn.V.hotFlattening_mem_Icc_of_ge
#print axioms ThermoBlowup.Dyn.V.hotflatv5_reference_of
#print axioms ThermoBlowup.Dyn.V.coldtrajv5_scalarcut_of
#print axioms ThermoBlowup.Dyn.V.hottempv5_initialdata_of
#print axioms ThermoBlowup.Dyn.V.hottempv5_reserve_of
-- DynV3 (Helper B, round 11): Initial spatial-derivative continuity & coldgradv5:strip
#print axioms ThermoBlowup.Dyn.V.abs_heatKernelX_le_gaussBound_of_one_le
#print axioms ThermoBlowup.Dyn.V.continuousWithinAt_dSpace_zero_of_duhamel
#print axioms ThermoBlowup.Dyn.V.exp_bounds_of_abs_le_two
#print axioms ThermoBlowup.Dyn.V.coldgradv5_strip_of
-- DynV4 (Helper B, round 11): reactbridgev5:near and reactbridgev5:convolution
#print axioms ThermoBlowup.Dyn.V.reactbridgev5_near_of
#print axioms ThermoBlowup.Dyn.V.reactbridgev5_convolution_gen_of
#print axioms ThermoBlowup.Dyn.V.reactbridgev5_convolution_of
-- DynV5 (Helper B, round 11): Corollary coldgradv5:physical
#print axioms ThermoBlowup.Dyn.V.coldgradv5_of_classical_even
#print axioms ThermoBlowup.Dyn.V.cold_reaction_error_of_depth
#print axioms ThermoBlowup.Dyn.V.coldgradv5_physical_of_depth_bound
#print axioms ThermoBlowup.Dyn.V.coldgradv5_physical_of
-- DynV6 (Helper B, round 11): Shared Hot-Chart Gradient Engine (for rawprepv5:theorem and hotfuelgradv5:prepared)
#print axioms ThermoBlowup.Dyn.V.chart_to_hotFuelChart
#print axioms ThermoBlowup.Dyn.V.hot_temp_cutoff_chart
#print axioms ThermoBlowup.Dyn.V.hot_fuel_cutoff_chart
-- DynV7 (Helper B, round 11): Theorem rawprepv5:theorem
#print axioms ThermoBlowup.Dyn.V.dilOp_cut_eq_raw_of_lt_Xi
#print axioms ThermoBlowup.Dyn.V.dilOp_cut_zero_of_gt_two_Xi
#print axioms ThermoBlowup.Dyn.V.mem_stripSet_of_Icc_cutPoint
#print axioms ThermoBlowup.Dyn.V.rawprepv5_theorem_of
-- DynV8 (Helper B, round 11): Corollary hotfuelgradv5:prepared
#print axioms ThermoBlowup.Dyn.V.hotfuelgradv5_prepared_of
-- DynV9 (Helper B, round 11): discharge of the inputs of the raw chart equations, of coldgradv5:physical and of rawprepv5:theorem
#print axioms ThermoBlowup.Dyn.V.coldtrajv5_depth_proved
#print axioms ThermoBlowup.Dyn.V.coldgradv5_physical_proved
#print axioms ThermoBlowup.Dyn.V.rawprepv5_theorem_proved
-- DynVIIA1 (Helper B, round 11): reference and chart helpers; fimiv7:rawvector
#print axioms ThermoBlowup.Dyn.VIIA.lt_exp_half_of_ge
#print axioms ThermoBlowup.Dyn.VIIA.monotoneOn_refA_of_deriv
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_initial_proved
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_rawvector_proved
#print axioms ThermoBlowup.Dyn.VIIA.eqOn_Ici_of_ae_ouMeasure
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved
-- DynVIIA10 (Helper B, round 11): Helpers, Regularity/Measurability, and Rows A & B for fimiv7:interior
#print axioms ThermoBlowup.Dyn.VIIA.interior_row_A8
#print axioms ThermoBlowup.Dyn.VIIA.interior_row_A9
#print axioms ThermoBlowup.Dyn.VIIA.interior_rows_B
-- DynVIIA11 (Helper B, round 11): Group C and Group D Row Bounds for fimiv7:interior
#print axioms ThermoBlowup.Dyn.VIIA.x2Norm_le_of_poly_bound
-- DynVIIA12 (Helper B, round 11): Final Assembly of Theorem fimiv7:interior
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_interior_of
-- DynVIIA2 (Helper B, round 11): fimiv7:pinderivative, fimiv7:projected, fimiv7:unstableODE
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_pinderivative_proved
#print axioms ThermoBlowup.Dyn.VIIA.fiveMode_psi_ofReal_eq
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_projected_of
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_unstableODE_of
-- DynVIIA3 (Helper B, round 11): fimiv7:reduced, fimiv7:identification (+ _full), fimiv7:residues
#print axioms ThermoBlowup.Dyn.VIIA.formNormSq_le_of_coupledLin
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_reduced_of
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_identification_and_pointwise_of
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_identification_full_of
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_identification_of
#print axioms ThermoBlowup.Dyn.VIIA.residues_assemble_of
#print axioms ThermoBlowup.Dyn.VIIA.refColAt_y0Norm_le_of
-- DynVIIA4 (Helper B, round 11): fimiv7:residues, fimiv7:rawX
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_residues_of
#print axioms ThermoBlowup.Dyn.VIIA.integrableOn_sq_gwHalf_of_poly
#print axioms ThermoBlowup.Dyn.VIIA.filtW_eq_cutV_sub_central_of_gaugeG_zero
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_rawX_of
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_P32_profiles_proved
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_P32_of
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_lambda2_of
-- DynVIIA5 (Helper B, round 11): Bochner Y₀/𝒴 norm toolkit, chart speed / slow-path bridge, and fimiv7:Farow
#print axioms ThermoBlowup.Dyn.VIIA.avgCLM_apply_of_formDomain
#print axioms ThermoBlowup.Dyn.VIIA.avgCLM_norm_le_of_bound
#print axioms ThermoBlowup.Dyn.VIIA.aestronglyMeasurable_y0Norm_of_aestronglyMeasurable
#print axioms ThermoBlowup.Dyn.VIIA.aestronglyMeasurable_augYNorm_of_aestronglyMeasurable
#print axioms ThermoBlowup.Dyn.VIIA.aestronglyMeasurable_splitKernel_of
#print axioms ThermoBlowup.Dyn.VIIA.aestronglyMeasurable_causalKernel_of
#print axioms ThermoBlowup.Dyn.VIIA.trajsourcev6_theorem_statement''_imp'
#print axioms ThermoBlowup.Dyn.VIIA.trajsourcev6_difference_statement''_imp'
#print axioms ThermoBlowup.Dyn.VIIA.chart_rho_ge_two_of_pathCtx
#print axioms ThermoBlowup.Dyn.VIIA.refMu_asymp_canon
#print axioms ThermoBlowup.Dyn.VIIA.chart_speed_two_sided_of_gauge
#print axioms ThermoBlowup.Dyn.VIIA.memLp_ouMeasure_of_poly_bound
#print axioms ThermoBlowup.Dyn.VIIA.integrableOn_sq_mul_gw_of_memLp
#print axioms ThermoBlowup.Dyn.VIIA.integrableOn_sq_mul_gwHalf_of_memLp
#print axioms ThermoBlowup.Dyn.VIIA.isPrepFinite_of_poly_bound
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_Farow_of
-- DynVIIA6 (Helper B, round 11): fimiv7:allpairinterface and fimiv7:pair
#print axioms ThermoBlowup.Dyn.VIIA.lawQB_le_sq_of_ge_one
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_allpairinterface_of
-- DynVIIA7 (Helper B, round 11): fimiv7:pair and fimiv7:cutprepared
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_pair_of
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_cutprepared_of
-- DynVIIA8 (Helper B, round 11): fimiv7:phase
#print axioms ThermoBlowup.Dyn.VIIA.memLp_ouMeasure_of_continuousOn_Ioi_poly
#print axioms ThermoBlowup.Dyn.VIIA.memLp_ouMeasure_of_continuousOn_Ioi_bdd
#print axioms ThermoBlowup.Dyn.VIIA.toLpOU_add_of_memLp
#print axioms ThermoBlowup.Dyn.VIIA.toLpOU_smul_of_memLp
#print axioms ThermoBlowup.Dyn.VIIA.psiFn_add_of_memLp
#print axioms ThermoBlowup.Dyn.VIIA.psiFn_smul_of_memLp
#print axioms ThermoBlowup.Dyn.VIIA.sigmaFn_add_of_memLp
#print axioms ThermoBlowup.Dyn.VIIA.sigmaFn_smul_of_memLp
#print axioms ThermoBlowup.Dyn.VIIA.sigmaFn_sub_of_memLp
#print axioms ThermoBlowup.Dyn.VIIA.abs_sigmaFn_le_of_bounds
#print axioms ThermoBlowup.Dyn.VIIA.x2Norm_le_of_prepFnNorm
#print axioms ThermoBlowup.Dyn.VIIA.abs_pinFnAt_mul_P_le_of_stripSup
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_phase_of
-- DynVIIA9 (Helper B, round 11): Infrastructure & Master Row Lemmas for fimiv7:interior
#print axioms ThermoBlowup.Dyn.VIIA.integral_mem_formDomain_of_integrable_sqrt_formNormSq
#print axioms ThermoBlowup.Dyn.VIIA.measurable_deriv_of_joint
#print axioms ThermoBlowup.Dyn.VIIA.stripSup_upgrade_of_T1_T2
#print axioms ThermoBlowup.Dyn.VIIA.integrableOn_augSpace_of_augYNorm_and_fst
#print axioms ThermoBlowup.Dyn.VIIA.augYNorm_nonneg_of
#print axioms ThermoBlowup.Dyn.VIIA.augYNorm_smul_le_of
#print axioms ThermoBlowup.Dyn.VIIA.aestronglyMeasurable_toLpOU_pair_of_joint
-- DynVIIB1 (Helper B, round 11): Core Spectral, Semigroup, Laplace, Observed-Kernel, and Reduced-Resolvent Results
#print axioms ThermoBlowup.Dyn.VIIB.resolvent_eq_of_isResolventOn
#print axioms ThermoBlowup.Dyn.VIIB.uc8_trick_of
#print axioms ThermoBlowup.Dyn.VIIB.uc8_laplace_of
#print axioms ThermoBlowup.Dyn.VIIB.stripSup_aestronglyMeasurable_of_continuousOn
#print axioms ThermoBlowup.Dyn.VIIB.uc8_rawobs_of
#print axioms ThermoBlowup.Dyn.VIIB.uc8_Sj_of
-- DynVIIB2 (Helper B, round 11): Central ODE, Weak Mode, and Amplitude Mode
#print axioms ThermoBlowup.Dyn.VIIB.uc8_amp_of
-- DynVIIB2a (Helper B, round 11): Shared Calculus & Scale Engine, Central ODE, and D4 Central Barriers
#print axioms ThermoBlowup.Dyn.VIIB.hasDerivWithinAt_Ici_of_hasDerivWithinAt_Icc
#print axioms ThermoBlowup.Dyn.VIIB.hasDerivWithinAt_Ici_of_tendsto_Ioo
#print axioms ThermoBlowup.Dyn.VIIB.c1Data_of_isAdmissibleDatum
#print axioms ThermoBlowup.Dyn.VIIB.dSpace_cont_zero_of_duhamel
#print axioms ThermoBlowup.Dyn.VIIB.dSpace_cont_zero_of_admissible
#print axioms ThermoBlowup.Dyn.VIIB.beta_monoOn_of_chartGaugeH1
#print axioms ThermoBlowup.Dyn.VIIB.memLp_of_poly_bound
#print axioms ThermoBlowup.Dyn.VIIB.memLp_of_integrableOn_sq
#print axioms ThermoBlowup.Dyn.VIIB.integrableOn_sq_of_memLp
-- DynVIIB2b (Helper B, round 11): Burning Density, Nonlinear Cutoff Commutator, and toLpOU/psiFn Helpers
#print axioms ThermoBlowup.Dyn.VIIB.psiFn_smul
#print axioms ThermoBlowup.Dyn.VIIB.psiFn_abs_le
#print axioms ThermoBlowup.Dyn.VIIB.toLpOU_nonlinExp_eq_burnSource
-- DynVIIB2c (Helper B, round 11): Central ODE
#print axioms ThermoBlowup.Dyn.VIIB.uc8_centralODE_of
-- DynVIIB2d (Helper B, round 11): Central Barriers Prep & Unified Central Forcing Budget
#print axioms ThermoBlowup.Dyn.VIIB.recip_le_one_of_coeff0
#print axioms ThermoBlowup.Dyn.VIIB.phi_memLp_of_five
-- DynVIIB2e (Helper B, round 11): uc8:weak and sourceGU_cont_env_of_admissible
#print axioms ThermoBlowup.Dyn.VIIB.uc8_weak_of
#print axioms ThermoBlowup.Dyn.VIIB.sourceGU_cont_env_of_admissible
-- DynVIIB3a (Helper B, round 11): Shared Classical Eigenfunction ODE, Flux, Norm, and Pin Bridge
#print axioms ThermoBlowup.Dyn.VIIB.eqOn_Ici_of_ae_ouMeasure
#print axioms ThermoBlowup.Dyn.VIIB.flux_tail_of_poly
#print axioms ThermoBlowup.Dyn.VIIB.pin_bounds_of_H5
#print axioms ThermoBlowup.Dyn.VIIB.y0Norm_eq_y0FnNorm_of_real
-- DynVIIB3a1 (Helper B, round 11): Proof of uc8:fastcol
#print axioms ThermoBlowup.Dyn.VIIB.uc8_fastcol_of
-- DynVIIB3a2 (Helper B, round 11): uc8:pinned (uc8_pinned_of)
#print axioms ThermoBlowup.Dyn.VIIB.uc8_pinned_of
-- DynVIIB3a2a (Helper B, round 11): uc8:pinned Helpers — Steps 0–2
#print axioms ThermoBlowup.Dyn.VIIB.PinnedInternal.polyGrowth_of_eqOn
-- DynVIIB3a2b (Helper B, round 11): uc8:pinned Helpers — Steps 3 & 5a
#print axioms ThermoBlowup.Dyn.VIIB.PinnedInternal.pinned_strip_step
#print axioms ThermoBlowup.Dyn.VIIB.PinnedInternal.pinned_x2_bounds
-- DynVIIB3a2c (Helper B, round 11): uc8:pinned Helpers — Step 5b, Scales & Polynomials
#print axioms ThermoBlowup.Dyn.VIIB.PinnedInternal.pinned_y0_prep_bounds
#print axioms ThermoBlowup.Dyn.VIIB.PinnedInternal.pinned_scale_bounds
#print axioms ThermoBlowup.Dyn.VIIB.PinnedInternal.pinned_polys_exist
-- DynVIIB3b (Helper B, round 11): Fast Eigenpair and Shared Analytic Helpers
#print axioms ThermoBlowup.Dyn.VIIB.reducedRes_norm_le_of_sphere
#print axioms ThermoBlowup.Dyn.VIIB.uc8_hY_bound
#print axioms ThermoBlowup.Dyn.VIIB.reducedRes_phi_of_ne
#print axioms ThermoBlowup.Dyn.VIIB.pair_eq_toLpOU_of_real
#print axioms ThermoBlowup.Dyn.VIIB.memLp_of_integrableOn_sq_gw
#print axioms ThermoBlowup.Dyn.VIIB.memLp_of_polyGrowth
#print axioms ThermoBlowup.Dyn.VIIB.polyGrowth_of_ouRep_bound
#print axioms ThermoBlowup.Dyn.VIIB.polyGrowth_of_qualHypQ'
#print axioms ThermoBlowup.Dyn.VIIB.isPrepFinite_of_quad
#print axioms ThermoBlowup.Dyn.VIIB.xNorm_add_le_of_ae
#print axioms ThermoBlowup.Dyn.VIIB.uc8_fast_of
#print axioms ThermoBlowup.Dyn.VIIB.uc8_fast_of_continuous
-- DynVIIB3b2 (Helper B, round 11): Frame Row-Derivative Estimate and Connection Coefficients
#print axioms ThermoBlowup.Dyn.VIIB.pinX_eq_ofReal_re_of_real
#print axioms ThermoBlowup.Dyn.VIIB.uc8_E3frame_of
#print axioms ThermoBlowup.Dyn.VIIB.uc8_E3frame_of_continuous
-- DynVIIB3b3 (Helper B, round 11): Proof of uc8:kappa
#print axioms ThermoBlowup.Dyn.VIIB.uc8_kappa_of
-- DynVIIB3c1 (Helper B, round 11): Exact Unstable ODEs
#print axioms ThermoBlowup.Dyn.VIIB.isPrepFinite_of_poly4
#print axioms ThermoBlowup.Dyn.VIIB.frameVarpi_le_of_H1
#print axioms ThermoBlowup.Dyn.VIIB.uc8_exactODE_of
#print axioms ThermoBlowup.Dyn.VIIB.uc8_forcing_alg_split
#print axioms ThermoBlowup.Dyn.VIIB.uc8_forcing_poly_dom
-- DynVIIB3c2 (Helper B, round 11): Tube Forcing Bounds
#print axioms ThermoBlowup.Dyn.VIIB.uc8_forcing_of
-- DynVIIB3c3 (Helper B, round 11): Outgoing Unstable Coordinates
#print axioms ThermoBlowup.Dyn.VIIB.uc8_outgoing_of
-- DynVIIB4a1 (Helper B, round 11): Initial Layer & Shared Chart-Path Helpers
#print axioms ThermoBlowup.Dyn.VIIB.pairFormDomain_of_ouDomain
#print axioms ThermoBlowup.Dyn.VIIB.beta_monoOn_of_pathCtx
#print axioms ThermoBlowup.Dyn.VIIB.uc8_initial_uniform
#print axioms ThermoBlowup.Dyn.VIIB.uc8_initial_of
-- DynVIIB4a2 (Helper B, round 11): Causal Restriction
#print axioms ThermoBlowup.Dyn.VIIB.ct17_causal_part1
#print axioms ThermoBlowup.Dyn.VIIB.ct17_causal_of
-- DynVIIB4b1 (Helper B, round 11): Forward Closure of Ambient Norms
#print axioms ThermoBlowup.Dyn.VIIB.uc8_ambient_of
-- DynVIIB4b2 (Helper B, round 11): Four-Parameter Family in Augmented Coordinates
#print axioms ThermoBlowup.Dyn.VIIB.contDiff_even_of_zero_near_zero
#print axioms ThermoBlowup.Dyn.VIIB.uc8_familylemma_of
-- DynVIIC1 (Helper B, round 11): Lemma rc9:physical
#print axioms ThermoBlowup.Dyn.VIIC.contDiff_iteratedDeriv_of_infty
#print axioms ThermoBlowup.Dyn.VIIC.SpaceCk.zero_of
#print axioms ThermoBlowup.Dyn.VIIC.gsource_of_clamp
#print axioms ThermoBlowup.Dyn.VIIC.hasDerivWithinAt_Ico_of_interior
#print axioms ThermoBlowup.Dyn.VIIC.hasFDerivWithinAt_strip_of_partials
#print axioms ThermoBlowup.Dyn.VIIC.JointBdd.zero_of
#print axioms ThermoBlowup.Dyn.VIIC.JointBdd.succ_of_fderiv
#print axioms ThermoBlowup.Dyn.VIIC.contDiff_slice_of_spaceCk
#print axioms ThermoBlowup.Dyn.VIIC.fullPhysicalSol_of_maxSol
#print axioms ThermoBlowup.Dyn.VIIC.exists_fullPhysicalSol
#print axioms ThermoBlowup.Dyn.VIIC.continuousOn_domTXθ_of_unif
#print axioms ThermoBlowup.Dyn.VIIC.rc9_physical_proved'
-- DynVIIC10 (Helper B, round 11): rc9:initialstate, evo:origin, evo:terminal
#print axioms ThermoBlowup.Dyn.VIIC.rc9_initialstate_of
#print axioms ThermoBlowup.Dyn.VIIC.evo_origin_of
#print axioms ThermoBlowup.Dyn.VIIC.evo_terminal_of
-- DynVIIC11 (Helper B, round 11): rc9:main, evo:vanishing, Repaired Reduction, & Final Assembly
#print axioms ThermoBlowup.Dyn.VIIC.shooting_family_of_statements''
#print axioms ThermoBlowup.Dyn.VIIC.blowupFramework_of_statements''
#print axioms ThermoBlowup.Dyn.VIIC.paperResults_of_partVII''
#print axioms ThermoBlowup.Dyn.VIIC.theoremA_of_partVII''
#print axioms ThermoBlowup.Dyn.VIIC.rc9_main_of_statements''
#print axioms ThermoBlowup.Dyn.VIIC.rc9_chart_of_cross
#print axioms ThermoBlowup.Dyn.VIIC.rc9_main_of
#print axioms ThermoBlowup.Dyn.VIIC.paperResults_of_remaining
#print axioms ThermoBlowup.Dyn.VIIC.theoremA_of_remaining
#print axioms ThermoBlowup.Dyn.VIIC.evo_vanishing_of
#print axioms ThermoBlowup.Dyn.VIIC.evo_vanishing_of_remaining
#print axioms ThermoBlowup.Dyn.VIIC.sharpness_of_remaining
#print axioms ThermoBlowup.Dyn.VIIC.intervals_of_remaining
-- DynVIIC2 (Helper B, round 11): Proof of Lemma rc9:layer
#print axioms ThermoBlowup.Dyn.VIIC.rc9_layer_proved'
-- DynVIIC3 (Helper B, round 11): Proofs of rc9:amp, rc9:Qfree, and rc9:frames
#print axioms ThermoBlowup.Dyn.VIIC.profileHypH1_H9_of_K_eq
#print axioms ThermoBlowup.Dyn.VIIC.gw_le_one_of_nonneg
#print axioms ThermoBlowup.Dyn.VIIC.gwNu_le_one_of_nonneg
#print axioms ThermoBlowup.Dyn.VIIC.mem_Icc_half_three_of_eta
#print axioms ThermoBlowup.Dyn.VIIC.rc9_amp_of
#print axioms ThermoBlowup.Dyn.VIIC.rc9_Qfree_of
#print axioms ThermoBlowup.Dyn.VIIC.rc9_frames_of_Qfree
#print axioms ThermoBlowup.Dyn.VIIC.rc9_frames_of
-- DynVIIC4 (Helper B, round 11): Proofs of rc9:fastloc, rc9:fast, and rc9:relfour
#print axioms ThermoBlowup.Dyn.VIIC.rc9_fastloc_of_Qfree
#print axioms ThermoBlowup.Dyn.VIIC.rc9_fastloc_of
#print axioms ThermoBlowup.Dyn.VIIC.rc9_fast_of_fastloc
#print axioms ThermoBlowup.Dyn.VIIC.rc9_fast_of
#print axioms ThermoBlowup.Dyn.VIIC.rc9_relfour_of_cols
#print axioms ThermoBlowup.Dyn.VIIC.rc9_relfour_of
-- DynVIIC5 (Helper B, round 11): Proof of rc9:negl and Shared Helpers
#print axioms ThermoBlowup.Dyn.VIIC.rpow_neg_le_inv_of_one_le
#print axioms ThermoBlowup.Dyn.VIIC.kp_small_of_a3
#print axioms ThermoBlowup.Dyn.VIIC.xc_small_of_a3
#print axioms ThermoBlowup.Dyn.VIIC.frameVarpi_le_of_eig_ge
#print axioms ThermoBlowup.Dyn.VIIC.colScale_eq_mul_of_eval
#print axioms ThermoBlowup.Dyn.VIIC.pin_vanishes_of_support
#print axioms ThermoBlowup.Dyn.VIIC.deriv_eq_zero_of_eq_zero_on_Ici
#print axioms ThermoBlowup.Dyn.VIIC.familyB0_bound_of_alphaRange
#print axioms ThermoBlowup.Dyn.VIIC.uniform_cont_of_compact_support
#print axioms ThermoBlowup.Dyn.VIIC.rc9_negl_of_cols
#print axioms ThermoBlowup.Dyn.VIIC.rc9_negl_of
-- DynVIIC6 (Helper B, round 11): Proof of rc9:admissible
#print axioms ThermoBlowup.Dyn.VIIC.rc9_admissible_of_cols
#print axioms ThermoBlowup.Dyn.VIIC.rc9_admissible_of
-- DynVIIC7 (Helper B, round 11): Proofs of rc9:closure and rc9:tubeimplies
#print axioms ThermoBlowup.Dyn.VIIC.rc9_closure_of_adm
#print axioms ThermoBlowup.Dyn.VIIC.rc9_closure_of
#print axioms ThermoBlowup.Dyn.VIIC.rc9_tubeimplies_of_closure
#print axioms ThermoBlowup.Dyn.VIIC.rc9_tubeimplies_of
-- DynVIIC8 (Helper B, round 11): Proof of rc9:reg
#print axioms ThermoBlowup.Dyn.VIIC.rc9_reg_of
-- DynVIIC9 (Helper B, round 11): Propositions rc9:chart and rc9:cont
#print axioms ThermoBlowup.Dyn.VIIC.rc9_chart_part_a_of
#print axioms ThermoBlowup.Dyn.VIIC.rc9_chart_of
#print axioms ThermoBlowup.Dyn.VIIC.rc9_cont_of
-- DynVI_1 (Helper B, round 11): Lemma cutresv6:identity and Corollary filteredprepv6:nearby
#print axioms ThermoBlowup.Dyn.VI.cutresv6_identity_proved
#print axioms ThermoBlowup.Dyn.VI.filteredprepv6_nearby_proved
-- DynVI_2 (Helper B, round 11): Central-mode identification, Lemma filteredprepv6:columns, and Proposition filteredprepv6:compatibility
#print axioms ThermoBlowup.Dyn.VI.xTildeNorm_sq_add_le_of_envelope
#print axioms ThermoBlowup.Dyn.VI.norm_toLpOU_ofReal_sq
#print axioms ThermoBlowup.Dyn.VI.integrableOn_pin_of_memLp
#print axioms ThermoBlowup.Dyn.VI.unit_real_sign_of_smul
#print axioms ThermoBlowup.Dyn.VI.cold_thermal_flux_of_eigenpair
#print axioms ThermoBlowup.Dyn.VI.filteredprepv6_columns_of
#print axioms ThermoBlowup.Dyn.VI.filteredprepv6_compatibility_of
-- DynVI_3 (Helper B, round 11): Lemma filteredprepv6:pinned, Lemma filteredprepv6:rawreserve, and Theorem filteredprepv6:theorem
#print axioms ThermoBlowup.Dyn.VI.memLp_of_envelope
#print axioms ThermoBlowup.Dyn.VI.two_le_rho_of_chartCtx
#print axioms ThermoBlowup.Dyn.VI.beta_mono_of_chartCtx_gauge
#print axioms ThermoBlowup.Dyn.VI.contDiff_one_FT_of_chartCtx
#print axioms ThermoBlowup.Dyn.VI.lawQB_nonneg_of_ge_neg_rho_mul
#print axioms ThermoBlowup.Dyn.VI.filteredprepv6_pinned_core
#print axioms ThermoBlowup.Dyn.VI.filteredprepv6_pinned_of
#print axioms ThermoBlowup.Dyn.VI.filteredprepv6_pinned_exists_cut
#print axioms ThermoBlowup.Dyn.VI.filteredprepv6_rawreserve_of
#print axioms ThermoBlowup.Dyn.VI.filteredprepv6_theorem_of
-- DynVI_4 (Helper B, round 11): Theorem cutresv6:small
#print axioms ThermoBlowup.Dyn.VI.cutresv6_small_of
-- DynVI_5 (Helper B, round 11): trajsourcev6:theorem and trajsourcev6:difference
#print axioms ThermoBlowup.Dyn.VI.trajsourcev6_theorem_gen_of
#print axioms ThermoBlowup.Dyn.VI.trajsourcev6_theorem_of
#print axioms ThermoBlowup.Dyn.VI.trajsourcev6_difference_gen_of
#print axioms ThermoBlowup.Dyn.VI.trajsourcev6_difference_of
-- GradTransport1 (Helper B, round 11): Slow-parameter utilities and the boundary barrier J (coldgradv5:theorem)
#print axioms ThermoBlowup.GradTransport.barrier_supersolution
#print axioms ThermoBlowup.GradTransport.barrierJ_weighted_le
#print axioms ThermoBlowup.GradTransport.barrierJ_L1_le
-- GradTransport2 (Helper B, round 11): Odd 2-periodic extension, weighted heat-derivative bounds, and global classical existence for u_θ = u_yy + β(θ) y u_y on [0, T] × [0, 1]
#print axioms ThermoBlowup.GradTransport.triShift_eq_of_Ico
#print axioms ThermoBlowup.GradTransport.triDist_of_mem_Icc
#print axioms ThermoBlowup.GradTransport.triShift_neg_of_ne
#print axioms ThermoBlowup.GradTransport.triShift_neg_of_eq
#print axioms ThermoBlowup.GradTransport.oddExt_of_Ioo
#print axioms ThermoBlowup.GradTransport.oddExt_of_Icc
#print axioms ThermoBlowup.GradTransport.abs_oddExt_eq_of_zero
#print axioms ThermoBlowup.GradTransport.triWeight_of_mem_Icc
-- GradTransport3 (Helper B, round 11): Two-variable chain rule, moving-endpoint Leibniz rule, piecewise-C² odd Duhamel formula, and short-time weighted gradient smoothing
#print axioms ThermoBlowup.GradTransport.integral_mul_deriv2_oddExt
-- GradTransport4 (Helper B, round 11): Backward adjoint, L^∞/L¹ decay, short-time smoothing, forcing convolutions, and duality
#print axioms ThermoBlowup.GradTransport.adjoint_grad_sup_pointwise
#print axioms ThermoBlowup.GradTransport.adjoint_grad_L1_pointwise
#print axioms ThermoBlowup.GradTransport.forcing_convolution_integral_le
-- GradTransport5 (Helper B, round 11): Duality identity, boundary-barrier bound, test functions, and smooth-coefficient bounds
#print axioms ThermoBlowup.GradTransport.c1Bump_eq_zero_of_abs_ge
#print axioms ThermoBlowup.GradTransport.c1Ramp_of_nonpos
#print axioms ThermoBlowup.GradTransport.c1Ramp_of_one_le
#print axioms ThermoBlowup.GradTransport.coldgradv5_sup_smooth
#print axioms ThermoBlowup.GradTransport.coldgradv5_L1_smooth
-- GradTransport6 (Helper B, round 11): Polynomial approximation, C¹ interval extensions, and Theorem coldgradv5:theorem
#print axioms ThermoBlowup.GradTransport.coldgradv5_sup_core
#print axioms ThermoBlowup.GradTransport.coldgradv5_L1_core
#print axioms ThermoBlowup.GradTransport.coldgradv5_sup
#print axioms ThermoBlowup.GradTransport.coldgradv5_L1
#print axioms ThermoBlowup.GradTransport.coldgradv5_theorem_proved
-- Left1 (Helper B, round 11): Lemma interframev4:kernel (complete pointwise + integrated form)
#print axioms ThermoBlowup.Left.thermalData_good_of_sector
#print axioms ThermoBlowup.Left.interframev4_kernel_full
-- Left2 (Helper B, round 11): Theorem pocketv4:reduction: exact N(a)/P error and contour neighborhoods
#print axioms ThermoBlowup.Left.pocketPs_eq_of_isMax
#print axioms ThermoBlowup.Left.pocketv4_objects_exist
#print axioms ThermoBlowup.Left.pocketv4_reduction_N_over_P
-- Left2a (Helper B, round 11): Pocket reduction with the exact N(a)/P block error (core operator & error estimates)
#print axioms ThermoBlowup.Left.red_opnorm_pocket_P
#print axioms ThermoBlowup.Left.blockErrP_le_scaled
#print axioms ThermoBlowup.Left.pocket_error_eventually_P
-- Left3 (Helper B, round 11): Corollary agmonv4:coupled: coupled high-scale kernels and prepared point rows for the family
#print axioms ThermoBlowup.Left.mulOp_eq_of_eq_f
#print axioms ThermoBlowup.Left.agmonv4_coupled_objects_exist
#print axioms ThermoBlowup.Left.agmonv4_coupled_family
-- Left4 (Helper B, round 11): Lemma centralv4:pole-count with the regularized determinant det₂
#print axioms ThermoBlowup.Left.mem_nonEig_coupled_of_schur
#print axioms ThermoBlowup.Left.centralv4_pole_count_circle
#print axioms ThermoBlowup.Left.centralv4_pole_count_multi
#print axioms ThermoBlowup.Left.centralv4_pole_count_family_example
-- Left4a (Helper B, round 11): Regularized Carleman–Fredholm determinant det₂ for Hilbert–Schmidt operators
#print axioms ThermoBlowup.Left.norm_deriv_le_of_sphere
#print axioms ThermoBlowup.Left.tendsto_det2_of_hsNorm
#print axioms ThermoBlowup.Left.det2_ne_zero_of_isUnit
#print axioms ThermoBlowup.Left.isHS_of_isTC
#print axioms ThermoBlowup.Left.isCompactOperator_of_isHS
-- SupplColdGrad: Theorem coldgradv5:theorem for fields of class C³ (supplement to GradTransport6.lean)
#print axioms ThermoBlowup.GradTransport.coldgradv5_theorem_final
-- SupplAllPair: the all-pair theorems with the amplitude condition for large parameters and with one rate for all J (supplement to ActualK10.lean)
#print axioms ThermoBlowup.Actual.exists_amp_ext
#print axioms ThermoBlowup.Actual.far_weaken
#print axioms ThermoBlowup.Actual.allpairv4_theorem_final
#print axioms ThermoBlowup.Actual.allpairv4_unnormalized_final
#print axioms ThermoBlowup.Actual.modalpairv4_theorem_final
-- SupplMixed: Corollary mixedsourcev4:unnormalized: the normalized sources with P_b(s) (supplement to ActualK8.lean)
#print axioms ThermoBlowup.Actual.gPrep_norm_le
#print axioms ThermoBlowup.Actual.prep_scale
#print axioms ThermoBlowup.Actual.prep_scale'
#print axioms ThermoBlowup.Actual.rep1
#print axioms ThermoBlowup.Actual.rep2
#print axioms ThermoBlowup.Actual.rep3
#print axioms ThermoBlowup.Actual.mixedsourcev4_replaced_final
-- SupplDomain: the common domain 𝒟₀ in physical terms and the closedness of the realization (supplement to Canon3.lean)
#print axioms ThermoBlowup.DomainDesc.ac_prim
#print axioms ThermoBlowup.DomainDesc.prim_mul_real
#print axioms ThermoBlowup.DomainDesc.re_prim
#print axioms ThermoBlowup.DomainDesc.im_prim
#print axioms ThermoBlowup.DomainDesc.cont_prim
#print axioms ThermoBlowup.DomainDesc.prim_mul
#print axioms ThermoBlowup.DomainDesc.ii_of_memLp
#print axioms ThermoBlowup.DomainDesc.IsH2.prod
#print axioms ThermoBlowup.DomainDesc.IsH2.ibp
#print axioms ThermoBlowup.DomainDesc.hw_pos
#print axioms ThermoBlowup.DomainDesc.hw_sq
#print axioms ThermoBlowup.DomainDesc.continuous_hw
#print axioms ThermoBlowup.DomainDesc.hasDerivAt_hw
#print axioms ThermoBlowup.DomainDesc.hasDerivAt_hw_inv
#print axioms ThermoBlowup.DomainDesc.ae_pos_vol
#print axioms ThermoBlowup.DomainDesc.ouMeasure_ac
#print axioms ThermoBlowup.DomainDesc.ac_ouMeasure
#print axioms ThermoBlowup.DomainDesc.memLp_hw
#print axioms ThermoBlowup.DomainDesc.ouRepD_prim
#print axioms ThermoBlowup.DomainDesc.memLp_x2
#print axioms ThermoBlowup.DomainDesc.isH2_of_domain
#print axioms ThermoBlowup.DomainDesc.coeff_eq
#print axioms ThermoBlowup.DomainDesc.domain_of_isH2
#print axioms ThermoBlowup.DomainDesc.mem_ouDomain_iff
#print axioms ThermoBlowup.DomainDesc.mem_range_dom0Incl_iff
#print axioms ThermoBlowup.DomainDesc.isRep2_domain
#print axioms ThermoBlowup.DomainDesc.fixedCoupledOp_ae
#print axioms ThermoBlowup.DomainDesc.isClosed_graph
#print axioms ThermoBlowup.DomainDesc.ampparamv4_domain_final
-- SupplGram: Corollary pinmodesv4:gram: the pairing matrix (supplement to Canon5.lean)
#print axioms ThermoBlowup.Canon.pinmodesv4_gram_pairing_final
-- SupplDrift: the dilation kernel as a tempered distribution (supplement to ActualK1.lean)
#print axioms ThermoBlowup.Actual.inner_eq_fourierInv
#print axioms ThermoBlowup.Actual.invFourierPair_eq
#print axioms ThermoBlowup.Actual.dist_identity
#print axioms ThermoBlowup.Actual.fourier_schwartz_integrable
#print axioms ThermoBlowup.Actual.invFourierPair_bound
#print axioms ThermoBlowup.Actual.exists_div_t
#print axioms ThermoBlowup.Actual.drift_core
#print axioms ThermoBlowup.Actual.driftkernelv4_distribution_final
-- SupplBoost: Lemma coldtrajv5:scalarcut: the boosted kernels at the chart parameters (supplement to DynV2.lean)
#print axioms ThermoBlowup.Actual.filtered_of_pointwise
#print axioms ThermoBlowup.Dyn.V.coldtrajv5_scalarcut_final
-- SupplRaw: Lemma fimiv7:rawvector: the reaction and the modal equation for unbounded operators (supplement to DynVIIA1.lean)
#print axioms ThermoBlowup.Dyn.VIIA.modal_unbounded
#print axioms ThermoBlowup.Dyn.VIIA.nonlin_eq
#print axioms ThermoBlowup.Dyn.VIIA.fimiv7_rawvector_final
-- PoleCycle: Riesz projections along the boundary of a region: cycles, generalized eigenvectors, traces of contour integrals
#print axioms ThermoBlowup.PoleCycle.finite_eigen
#print axioms ThermoBlowup.PoleCycle.exists_radius
#print axioms ThermoBlowup.PoleCycle.Cycle.mem_image
#print axioms ThermoBlowup.PoleCycle.Cycle.contOn
#print axioms ThermoBlowup.PoleCycle.Cycle.isCompact_image
#print axioms ThermoBlowup.PoleCycle.Cycle.comp_contOn
#print axioms ThermoBlowup.PoleCycle.Cycle.ii
#print axioms ThermoBlowup.PoleCycle.Cycle.int_congr
#print axioms ThermoBlowup.PoleCycle.Cycle.int_add
#print axioms ThermoBlowup.PoleCycle.Cycle.int_sub
#print axioms ThermoBlowup.PoleCycle.Cycle.int_sum
#print axioms ThermoBlowup.PoleCycle.Cycle.int_const_smul
#print axioms ThermoBlowup.PoleCycle.Cycle.int_smul_const
#print axioms ThermoBlowup.PoleCycle.Cycle.int_clm
#print axioms ThermoBlowup.PoleCycle.Cycle.int_deriv
#print axioms ThermoBlowup.PoleCycle.Cycle.int_ball
#print axioms ThermoBlowup.PoleCycle.Cycle.int_pow
#print axioms ThermoBlowup.PoleCycle.Cycle.two_pi_wind
#print axioms ThermoBlowup.PoleCycle.Gen.eq_zero
#print axioms ThermoBlowup.PoleCycle.Gen.res
#print axioms ThermoBlowup.PoleCycle.proj_apply
#print axioms ThermoBlowup.PoleCycle.proj_gen
#print axioms ThermoBlowup.PoleCycle.compl_part
#print axioms ThermoBlowup.PoleCycle.cycle_proj_package
#print axioms ThermoBlowup.PoleCycle.btr_cycle
#print axioms ThermoBlowup.PoleCycle.blk_cycle
#print axioms ThermoBlowup.PoleCycle.blk_smul_sub
#print axioms ThermoBlowup.PoleCycle.rank_sub_rank_cycle
-- PoleCount: Lemma centralv4:pole-count for a region with an arbitrary boundary; algebraic multiplicities
#print axioms ThermoBlowup.PoleCycle.det2_wind_cycle
#print axioms ThermoBlowup.PoleCycle.Gen.zero
#print axioms ThermoBlowup.PoleCycle.Gen.succ
#print axioms ThermoBlowup.PoleCycle.Gen.mono
#print axioms ThermoBlowup.PoleCycle.Gen.add
#print axioms ThermoBlowup.PoleCycle.Gen.smul
#print axioms ThermoBlowup.PoleCycle.genSpace_eq_bot_iff
#print axioms ThermoBlowup.PoleCycle.algCount_eq_sum
#print axioms ThermoBlowup.PoleCycle.proj_prodMap
#print axioms ThermoBlowup.PoleCycle.isUnit_one_sub_kOp
#print axioms ThermoBlowup.PoleCycle.specSpace_empty
#print axioms ThermoBlowup.PoleCycle.centralv4_pole_count_final
#print axioms ThermoBlowup.PoleCycle.centralv4_pole_count_multiplicities
#print axioms ThermoBlowup.PoleCycle.circleCycle_int
#print axioms ThermoBlowup.PoleCycle.circleCycle_image
#print axioms ThermoBlowup.PoleCycle.isBoundary_circle
#print axioms ThermoBlowup.PoleCycle.Cycle.minus_image
#print axioms ThermoBlowup.PoleCycle.Cycle.minus_int
#print axioms ThermoBlowup.PoleCycle.IsBoundary.diff
-- ConvKernel: convolutions of a frozen kernel with sources along a slow path: nearby and separated parameters
#print axioms ThermoBlowup.Conv.conv_piece
#print axioms ThermoBlowup.Conv.conv_main
-- ConvSource: sources of the frozen convolutions at two nearby profiles: prepared, burning, reaction and ordinary inputs; measurability in time
#print axioms ThermoBlowup.Conv.near_scales
#print axioms ThermoBlowup.Conv.prep_near
#print axioms ThermoBlowup.Conv.memLp_of_sq
#print axioms ThermoBlowup.Conv.prep_norm_le
#print axioms ThermoBlowup.Conv.cut_range
#print axioms ThermoBlowup.Conv.op_prep
#print axioms ThermoBlowup.Conv.ord_env
#print axioms ThermoBlowup.Conv.burnOp_toLpOU
#print axioms ThermoBlowup.Conv.prof_E_eq
#print axioms ThermoBlowup.Conv.continuous_profEvalE
#print axioms ThermoBlowup.Conv.burn_near
#print axioms ThermoBlowup.Conv.measurable_reactDiff
#print axioms ThermoBlowup.Conv.react_near
#print axioms ThermoBlowup.Conv.aesm_toLpOU
#print axioms ThermoBlowup.Conv.aesm_pair
#print axioms ThermoBlowup.Conv.prof_joint_meas
-- ConvFrozen: SlowPath, Amplitude, FrozenMoments, FrozenBound; the convolution bounds for the four kinds of inputs
#print axioms ThermoBlowup.Conv.Amplitude.ratio
#print axioms ThermoBlowup.Conv.spC_pos
#print axioms ThermoBlowup.Conv.SlowPath.near
#print axioms ThermoBlowup.Conv.SlowPath.cont
#print axioms ThermoBlowup.Conv.FrozenBound.mono
#print axioms ThermoBlowup.Conv.FrozenBound.congr
#print axioms ThermoBlowup.Conv.FrozenBound.add
#print axioms ThermoBlowup.Conv.conv_core
#print axioms ThermoBlowup.Conv.Pstar_le_exp
#print axioms ThermoBlowup.Conv.Pstar_rpow_le
#print axioms ThermoBlowup.Conv.poly_Pstar_small
#print axioms ThermoBlowup.Conv.PreparedBound.smul
#print axioms ThermoBlowup.Conv.one_add_pow_near
#print axioms ThermoBlowup.Conv.rpow_le_one_add_pow
#print axioms ThermoBlowup.Conv.beta_large
#print axioms ThermoBlowup.Conv.beta_path
#print axioms ThermoBlowup.Conv.pairToX2_smul
#print axioms ThermoBlowup.Conv.prep_conv
#print axioms ThermoBlowup.Conv.exp_absorb
#print axioms ThermoBlowup.Conv.burn_conv
#print axioms ThermoBlowup.Conv.ord_conv
#print axioms ThermoBlowup.Conv.stripSet_mono
#print axioms ThermoBlowup.Conv.react_far
#print axioms ThermoBlowup.Conv.react_conv
-- ConvInst: the moments of the reduced and full frozen kernels at all rates, of their field components and of their boosted observations
#print axioms ThermoBlowup.Conv.mom_dom
#print axioms ThermoBlowup.Conv.mom_congr
#print axioms ThermoBlowup.Conv.mom_comb
#print axioms ThermoBlowup.Conv.invF_comp_right
#print axioms ThermoBlowup.Conv.FrozenMoments.change_cut
#print axioms ThermoBlowup.Conv.FrozenMoments.mono
#print axioms ThermoBlowup.Conv.boostK_comp_le
#print axioms ThermoBlowup.Conv.norm_le_obsBoost
#print axioms ThermoBlowup.Conv.boostK_norm_le
#print axioms ThermoBlowup.Conv.mord_fuel
#print axioms ThermoBlowup.Conv.YMoments.cut
#print axioms ThermoBlowup.Conv.XMoments.cut
#print axioms ThermoBlowup.Conv.comp_meas
#print axioms ThermoBlowup.Conv.YMoments.of_boost
#print axioms ThermoBlowup.Conv.YMoments.boost
#print axioms ThermoBlowup.Conv.le_poly
#print axioms ThermoBlowup.Conv.frozen_kernels
-- ConvFinal: Theorem trajsourcev6:theorem, Corollaries reactbridgev5:convolution, trajsourcev6:difference
#print axioms ThermoBlowup.Conv.all_kernels
#print axioms ThermoBlowup.Conv.rpow_far
#print axioms ThermoBlowup.Conv.rpow_far_one
#print axioms ThermoBlowup.Conv.far_fin
#print axioms ThermoBlowup.Conv.totY_fin
#print axioms ThermoBlowup.Conv.totX_fin
#print axioms ThermoBlowup.Conv.poly_up
#print axioms ThermoBlowup.Conv.FrozenBound.sum
#print axioms ThermoBlowup.Conv.FrozenBoundSum.mono
#print axioms ThermoBlowup.Conv.trajsourcev6_theorem_final
#print axioms ThermoBlowup.Conv.rpow_far_two
#print axioms ThermoBlowup.Conv.farR_fin
#print axioms ThermoBlowup.Conv.farT_fin
#print axioms ThermoBlowup.Conv.reactbridgev5_convolution_final
#print axioms ThermoBlowup.Conv.linOp_diff
#print axioms ThermoBlowup.Conv.pairToX2_add
#print axioms ThermoBlowup.Conv.mu_props
#print axioms ThermoBlowup.Conv.Amplitude.mul_Pstar
#print axioms ThermoBlowup.Conv.braces_tendsto
#print axioms ThermoBlowup.Conv.diff_tot
#print axioms ThermoBlowup.Conv.diff_far
#print axioms ThermoBlowup.Conv.memLp_rmul
#print axioms ThermoBlowup.Conv.memLp_radd
#print axioms ThermoBlowup.Conv.react_memLp
#print axioms ThermoBlowup.Conv.trajsourcev6_difference_final
-- ConvExtra: the actual multiplier ω_* and the actual tube scale Δ in the frozen convolution statements
#print axioms ThermoBlowup.Conv.omegaStar_out
#print axioms ThermoBlowup.Conv.deltaScale_amplitude
-- TermPDE: Corollary evo:terminal, heat-kernel part: far kernel bound, localized source budget, near/far source along a clock, heat average at a short lag, existence of the terminal limit
#print axioms ThermoBlowup.Terminal.le_pi_mul_exp
#print axioms ThermoBlowup.Terminal.ker_far_le
#print axioms ThermoBlowup.Terminal.cutoffR_cont
#print axioms ThermoBlowup.Terminal.integrable_cutoffR
#print axioms ThermoBlowup.Terminal.integral_cutoffR_le
#print axioms ThermoBlowup.Terminal.cutInt_continuousOn
#print axioms ThermoBlowup.Terminal.cutInt_hasDerivAt
#print axioms ThermoBlowup.Terminal.cutInt_deriv_eq
#print axioms ThermoBlowup.Terminal.fuel_cut_budget
#print axioms ThermoBlowup.Terminal.farK_nonneg
#print axioms ThermoBlowup.Terminal.source_near_far
#print axioms ThermoBlowup.Terminal.heat_avg_freeze
#print axioms ThermoBlowup.Terminal.srcConv_cont
#print axioms ThermoBlowup.Terminal.source_chart_bound
#print axioms ThermoBlowup.Terminal.exists_limit_of_duhamel
-- TermProfile: Corollary evo:terminal: w₀(x) = 2 log P_b + log(ν/2) − 2 log x + o(1) uniformly in x ≥ 2; the scales in the notation of the statement layer
#print axioms ThermoBlowup.Terminal.abs_log_le_two
#print axioms ThermoBlowup.Terminal.scales_sharp
#print axioms ThermoBlowup.Terminal.profW_sharp
-- TermChart: Corollary evo:terminal: derivatives of B, q, L, log β along the chart, spatially constant barriers for F and T, the exterior comparison, the time lag
#print axioms ThermoBlowup.Terminal.TChart.rho2
#print axioms ThermoBlowup.Terminal.TChart.beta1
#print axioms ThermoBlowup.Terminal.TChart.beta0
#print axioms ThermoBlowup.Terminal.TChart.K0
#print axioms ThermoBlowup.Terminal.TChart.q0
#print axioms ThermoBlowup.Terminal.TChart.B0
#print axioms ThermoBlowup.Terminal.TChart.e0
#print axioms ThermoBlowup.Terminal.TChart.A0
#print axioms ThermoBlowup.Terminal.TChart.a1
#print axioms ThermoBlowup.Terminal.TChart.Amu
#print axioms ThermoBlowup.Terminal.TChart.p1
#print axioms ThermoBlowup.Terminal.TChart.dB_eq
#print axioms ThermoBlowup.Terminal.TChart.dB_ge
#print axioms ThermoBlowup.Terminal.TChart.hasDerivAt_logbeta
#print axioms ThermoBlowup.Terminal.TChart.hasDerivAt_q
#print axioms ThermoBlowup.Terminal.TChart.hasDerivAt_B
#print axioms ThermoBlowup.Terminal.TChart.hasDerivAt_L
#print axioms ThermoBlowup.Terminal.TChart.hasDerivAt_tau
#print axioms ThermoBlowup.Terminal.TChart.cont_q
#print axioms ThermoBlowup.Terminal.TChart.cont_logbeta
#print axioms ThermoBlowup.Terminal.TChart.cont_B
#print axioms ThermoBlowup.Terminal.TChart.cont_L
#print axioms ThermoBlowup.Terminal.TChart.cont_T
#print axioms ThermoBlowup.Terminal.TChart.cont_F
#print axioms ThermoBlowup.Terminal.TChart.mono_B
#print axioms ThermoBlowup.Terminal.TChart.mono_q
#print axioms ThermoBlowup.Terminal.TChart.mono_beta
#print axioms ThermoBlowup.Terminal.TChart.anti_L
#print axioms ThermoBlowup.Terminal.TChart.anti_K
#print axioms ThermoBlowup.Terminal.TChart.amp_exists
#print axioms ThermoBlowup.Terminal.TChart.T_nonneg
#print axioms ThermoBlowup.Terminal.TChart.F_pos
#print axioms ThermoBlowup.Terminal.TChart.T_pow_le
#print axioms ThermoBlowup.Terminal.TChart.hasDerivAt_T
#print axioms ThermoBlowup.Terminal.TChart.dT_ge
#print axioms ThermoBlowup.Terminal.TChart.dF_nonneg
#print axioms ThermoBlowup.Terminal.TChart.exterior_barrier
#print axioms ThermoBlowup.Terminal.TChart.clock_lag
#print axioms ThermoBlowup.Terminal.TChart.ext_budget
#print axioms ThermoBlowup.Terminal.TChart.near_budget
-- TermSource: Corollary evo:terminal: the heat produced after a chart time
#print axioms ThermoBlowup.Terminal.TChart.tau_lt
#print axioms ThermoBlowup.Terminal.TChart.tau_mono
#print axioms ThermoBlowup.Terminal.TChart.exists_chart_time
#print axioms ThermoBlowup.Terminal.TChart.source_after
-- TermHot: Corollary evo:terminal: the hot bounds (N3) in physical variables
#print axioms ThermoBlowup.Terminal.pow_sub_pow_le_mul
#print axioms ThermoBlowup.Terminal.law_identity
#print axioms ThermoBlowup.Terminal.tchart_of
#print axioms ThermoBlowup.Terminal.lam_sq
#print axioms ThermoBlowup.Terminal.two_log_lam
#print axioms ThermoBlowup.Terminal.lam_pos'
#print axioms ThermoBlowup.Terminal.hot_values
-- TermStatic: Corollary evo:terminal: what holds for all large β
#print axioms ThermoBlowup.Terminal.ev_scales
#print axioms ThermoBlowup.Terminal.ev_poly
#print axioms ThermoBlowup.Terminal.ev_delta
#print axioms ThermoBlowup.Terminal.ev_hotC
#print axioms ThermoBlowup.Terminal.ev_cut
#print axioms ThermoBlowup.Terminal.ev_loglog
#print axioms ThermoBlowup.Terminal.ev_logP
#print axioms ThermoBlowup.Terminal.ev_logP3
#print axioms ThermoBlowup.Terminal.ev_B
-- TermExterior: Corollary evo:terminal: T ≤ Θ + (−B + 3 log β)/q away from the origin
#print axioms ThermoBlowup.Terminal.ev_statX
#print axioms ThermoBlowup.Terminal.TCtx.ν0
#print axioms ThermoBlowup.Terminal.TCtx.τmem
#print axioms ThermoBlowup.Terminal.TCtx.Kmem
#print axioms ThermoBlowup.Terminal.TCtx.good
#print axioms ThermoBlowup.Terminal.TCtx.lam_le
#print axioms ThermoBlowup.Terminal.TCtx.hot
#print axioms ThermoBlowup.Terminal.TCtx.le_tT_mid
#print axioms ThermoBlowup.Terminal.TCtx.fuel_at_edge
#print axioms ThermoBlowup.Terminal.TCtx.le_tT_ext
#print axioms ThermoBlowup.Terminal.TCtx.le_tT
-- TermLimit: Corollary evo:terminal: boundedness on {|X| ≥ r} and the terminal limit
#print axioms ThermoBlowup.Terminal.TCtx.Fs0
#print axioms ThermoBlowup.Terminal.TCtx.B_tendsto
#print axioms ThermoBlowup.Terminal.TCtx.beta_tendsto
#print axioms ThermoBlowup.Terminal.TCtx.late
#print axioms ThermoBlowup.Terminal.TCtx.ext_src
#print axioms ThermoBlowup.Terminal.TCtx.E2_spec
#print axioms ThermoBlowup.Terminal.TCtx.slice
#print axioms ThermoBlowup.Terminal.TCtx.src_ext
#print axioms ThermoBlowup.Terminal.TCtx.exterior_bounded
#print axioms ThermoBlowup.Terminal.TCtx.terminal_limit
-- TermFreeze: Corollary evo:terminal: source and heat average after the matching time
#print axioms ThermoBlowup.Terminal.TCtx.hot_lam
#print axioms ThermoBlowup.Terminal.TCtx.log_lam
#print axioms ThermoBlowup.Terminal.TCtx.lam_ratio
#print axioms ThermoBlowup.Terminal.TCtx.hotY_le
#print axioms ThermoBlowup.Terminal.TCtx.ev_late
#print axioms ThermoBlowup.Terminal.TCtx.near_source
#print axioms ThermoBlowup.Terminal.TCtx.log_half_ge
#print axioms ThermoBlowup.Terminal.TCtx.lag_bound
#print axioms ThermoBlowup.Terminal.TCtx.avg_freeze
-- TermMain: Corollary evo:terminal: freezing after the matching time, the matching time, the scalings, evo_terminal_final
#print axioms ThermoBlowup.Terminal.TCtx.growth
#print axioms ThermoBlowup.Terminal.TCtx.small_terms
#print axioms ThermoBlowup.Terminal.TCtx.freeze
#print axioms ThermoBlowup.Terminal.TCtx.lam_cont
#print axioms ThermoBlowup.Terminal.TCtx.lam_tendsto
#print axioms ThermoBlowup.Terminal.TCtx.matching
#print axioms ThermoBlowup.Terminal.TCtx.bracket_bdd
#print axioms ThermoBlowup.Terminal.TCtx.Wh_div_B
#print axioms ThermoBlowup.Terminal.TCtx.P_ratio
#print axioms ThermoBlowup.Terminal.TCtx.a_ratio
#print axioms ThermoBlowup.Terminal.TCtx.terminal_expansion
#print axioms ThermoBlowup.Terminal.terminalInputs
#print axioms ThermoBlowup.Terminal.evo_terminal_final
-- EvoFinal: Corollary evo:origin for every profile family
#print axioms ThermoBlowup.Terminal.evo_origin_final
-- FinalMainsec: the bounds of Section rc9:mainsec for the final family
#print axioms ThermoBlowup.Dyn.Final.y0FnNorm_sign
#print axioms ThermoBlowup.Dyn.Final.mainsec_flip
#print axioms ThermoBlowup.Dyn.Final.final_mainsec
-- FinalProfileHyp: (H1)–(H9) for all large β with polynomial and constants independent of the cuts
#print axioms ThermoBlowup.Dyn.PF.canon_profile_H1_deg
#print axioms ThermoBlowup.Dyn.PF.canon_profile_H2_deg
#print axioms ThermoBlowup.Dyn.PF.canon_profile_H5_deg
#print axioms ThermoBlowup.Dyn.PF.canon_profile_H6_deg
#print axioms ThermoBlowup.Dyn.PF.canon_profile_H8_deg
#print axioms ThermoBlowup.Dyn.PF.canon_profile_H9_deg
#print axioms ThermoBlowup.Dyn.PF.profileHypH1_H9_mono
#print axioms ThermoBlowup.Dyn.PF.oneAddPow_le_unif
#print axioms ThermoBlowup.Dyn.PF.profileHypH1_H9_unif
-- FinalSmooth: the reference profile and the columns of all modes are C^∞ in x
#print axioms ThermoBlowup.Dyn.Final.contDiff_of_linear_system
#print axioms ThermoBlowup.Dyn.Final.even_derivs
#print axioms ThermoBlowup.Dyn.Final.columns_contDiff
-- FinalAux: scales, eigenvalues, central pin values and the annulus envelope for the final family
#print axioms ThermoBlowup.Dyn.Final.exists_hotFlattening
#print axioms ThermoBlowup.Dyn.Final.hνI
#print axioms ThermoBlowup.Dyn.Final.frame_eigs
#print axioms ThermoBlowup.Dyn.Final.ev_mu
#print axioms ThermoBlowup.Dyn.Final.eig_frame2_ge
#print axioms ThermoBlowup.Dyn.Final.frameVarpi_frame1_le
#print axioms ThermoBlowup.Dyn.Final.pinCoeff_central_le
#print axioms ThermoBlowup.Dyn.Final.ev_mono
#print axioms ThermoBlowup.Dyn.Final.yh_le
#print axioms ThermoBlowup.Dyn.Final.annulus_envelope
#print axioms ThermoBlowup.Dyn.Final.ev_profF_nonneg
-- FinalDatum: joint smoothness of the four-parameter data in (α, X)
#print axioms ThermoBlowup.Dyn.Final.contDiffOn_iteratedDeriv_right
#print axioms ThermoBlowup.Dyn.Final.contDiff_abs_cut
#print axioms ThermoBlowup.Dyn.Final.family_contDiffOn
#print axioms ThermoBlowup.Dyn.Final.family_smooth
-- FinalNegl: copy of the proof of rc9:negl with the column statements of the final family
#print axioms ThermoBlowup.Dyn.Final.rc9_negl_of_final_cols
-- FinalAdmissible: Theorem rc9:admissible for the final family, from Lemma uc8:familylemma
#print axioms ThermoBlowup.Dyn.Final.admInputs_final
#print axioms ThermoBlowup.Dyn.Final.rc9_admissible_of_final_cols
#print axioms ThermoBlowup.Dyn.Final.rc9_admissible_final
-- ChartCalc: Proposition rc9:chart (a): fields that are C¹ in the chart variables, with values in the Gaussian spaces
#print axioms ThermoBlowup.ChartC1.contDiffOn_one_iff_open
#print axioms ThermoBlowup.ChartC1.SC1.mono
#print axioms ThermoBlowup.ChartC1.SC1.add
#print axioms ThermoBlowup.ChartC1.SC1.sub
#print axioms ThermoBlowup.ChartC1.SC1.mul
#print axioms ThermoBlowup.ChartC1.SC1.const
#print axioms ThermoBlowup.ChartC1.SC1.of_contDiffOn
#print axioms ThermoBlowup.ChartC1.SC1.clm
#print axioms ThermoBlowup.ChartC1.SC1.clm_apply
#print axioms ThermoBlowup.ChartC1.SC1.prodMk
#print axioms ThermoBlowup.ChartC1.SC1.of_local
#print axioms ThermoBlowup.ChartC1.SC1.concl
#print axioms ThermoBlowup.ChartC1.mapsFst'
#print axioms ThermoBlowup.ChartC1.XC1.add
#print axioms ThermoBlowup.ChartC1.XC1.sub
#print axioms ThermoBlowup.ChartC1.XC1.mul
#print axioms ThermoBlowup.ChartC1.XC1.scalar
#print axioms ThermoBlowup.ChartC1.XC1.param
#print axioms ThermoBlowup.ChartC1.XC1.cut
#print axioms ThermoBlowup.ChartC1.XC1.cont_apply
#print axioms ThermoBlowup.ChartC1.XC1.sect
#print axioms ThermoBlowup.ChartC1.LocPoly.add
#print axioms ThermoBlowup.ChartC1.LocPoly.sub
#print axioms ThermoBlowup.ChartC1.LocPoly.mul
#print axioms ThermoBlowup.ChartC1.LocPoly.scalar
#print axioms ThermoBlowup.ChartC1.LocPoly.of_support
#print axioms ThermoBlowup.ChartC1.tendsto_toLpOU
#print axioms ThermoBlowup.ChartC1.hasFDerivAt_of_line
#print axioms ThermoBlowup.ChartC1.memLp_of_locPoly
#print axioms ThermoBlowup.ChartC1.toLpOU_add_smul_apply
#print axioms ThermoBlowup.ChartC1.toLpOU_basis_sum
#print axioms ThermoBlowup.ChartC1.XC1.toLp
-- ChartFlow: Proposition rc9:chart (a): the physical flow, reflected at τ = 0, in the chart variables
#print axioms ThermoBlowup.ChartC1.reflT_of_nonneg
#print axioms ThermoBlowup.ChartC1.reflT_of_neg
#print axioms ThermoBlowup.ChartC1.isOpen_absLt
#print axioms ThermoBlowup.ChartC1.XC1.phys
#print axioms ThermoBlowup.ChartC1.flow_comp
#print axioms ThermoBlowup.ChartC1.flowC1_refl
-- ChartField: Proposition rc9:chart (a): the cut and the augmented field as C¹ fields on the chart
#print axioms ThermoBlowup.ChartC1.isOpen_V₀
#print axioms ThermoBlowup.ChartC1.cd_β
#print axioms ThermoBlowup.ChartC1.cd_K
#print axioms ThermoBlowup.ChartC1.cd_k
#print axioms ThermoBlowup.ChartC1.cd_τ
#print axioms ThermoBlowup.ChartC1.cd_h
#print axioms ThermoBlowup.ChartC1.scalars_contDiffOn
#print axioms ThermoBlowup.ChartC1.chartDom_mono
#print axioms ThermoBlowup.ChartC1.secOpen_chartDom
#print axioms ThermoBlowup.ChartC1.supp_of_zero
#print axioms ThermoBlowup.ChartC1.field_C1
-- ChartRows: Proposition rc9:chart (a): the modal coefficients and the pin as C¹ functions on the chart
#print axioms ThermoBlowup.ChartC1.pinH_toX2_memLp
#print axioms ThermoBlowup.ChartC1.sc1_functional
#print axioms ThermoBlowup.ChartC1.toX2_C1
#print axioms ThermoBlowup.ChartC1.mode_C1
#print axioms ThermoBlowup.ChartC1.pinCoeff_C1
#print axioms ThermoBlowup.ChartC1.pinU_C1
-- ChartEvol: Proposition rc9:chart (c): the localized equation at a chart state, up to τ = 0
#print axioms ThermoBlowup.ChartC1.lineT_zero
#print axioms ThermoBlowup.ChartC1.raw_algebra_u
#print axioms ThermoBlowup.ChartC1.raw_algebra_v
#print axioms ThermoBlowup.ChartC1.aug_dir
-- ChartPhase: Proposition rc9:chart (c): the field along the chart vector field in the Gaussian space
#print axioms ThermoBlowup.ChartC1.pflow_of
#print axioms ThermoBlowup.ChartC1.st_line
#print axioms ThermoBlowup.ChartC1.state_classical
#print axioms ThermoBlowup.ChartC1.toX2_congr_pos
#print axioms ThermoBlowup.ChartC1.aug_vec
-- ChartSigma: Proposition rc9:chart: the constraint functional σ_β(U) and ℓ_β(R) on the chart
#print axioms ThermoBlowup.ChartC1.InL2.add_mul
#print axioms ThermoBlowup.ChartC1.InL2.add
#print axioms ThermoBlowup.ChartC1.InL2.sub
#print axioms ThermoBlowup.ChartC1.InL2.zero
#print axioms ThermoBlowup.ChartC1.InL2.const_mul
#print axioms ThermoBlowup.ChartC1.InL2.congr
#print axioms ThermoBlowup.ChartC1.InL2.of_poly
#print axioms ThermoBlowup.ChartC1.InL2.of_classical
#print axioms ThermoBlowup.ChartC1.psiFn_eq
#print axioms ThermoBlowup.ChartC1.psiFn_lin
#print axioms ThermoBlowup.ChartC1.sigmaFn_lin
#print axioms ThermoBlowup.ChartC1.psiFn_congr_pos
#print axioms ThermoBlowup.ChartC1.sigmaFn_congr_pos
#print axioms ThermoBlowup.ChartC1.Psi_eq
#print axioms ThermoBlowup.ChartC1.psiFn_beta
#print axioms ThermoBlowup.ChartC1.psiDotFn_eq
#print axioms ThermoBlowup.ChartC1.sigmaDotFn_eq
#print axioms ThermoBlowup.ChartC1.sigmaE_eq
#print axioms ThermoBlowup.ChartC1.mode_line
#print axioms ThermoBlowup.ChartC1.sigma_line
#print axioms ThermoBlowup.ChartC1.sigma_pin_C1
-- ChartInput: Proposition rc9:chart (a): ∂_hU and the extension to τ < 0
#print axioms ThermoBlowup.ChartC1.aug_phase
#print axioms ThermoBlowup.ChartC1.reflT_fun
#print axioms ThermoBlowup.ChartC1.refl_pos
#print axioms ThermoBlowup.ChartC1.refl_neg
#print axioms ThermoBlowup.ChartC1.XC1.mono
#print axioms ThermoBlowup.ChartC1.LocPoly.mono
#print axioms ThermoBlowup.ChartC1.SC1.congr
#print axioms ThermoBlowup.ChartC1.pZero_mem
#print axioms ThermoBlowup.ChartC1.pNeg_mem
#print axioms ThermoBlowup.ChartC1.reflOf_sig
#print axioms ThermoBlowup.ChartC1.reflOf_pin
-- ChartPart2: Proposition rc9:chart (a), (c): regularity, ∂_hσ(U) and −∂_zG·Φ = 𝔥⁰ for the parametric physical flow
#print axioms ThermoBlowup.ChartC1.ChartPart2H.toPart2
#print axioms ThermoBlowup.ChartC1.inL2_cutoff
#print axioms ThermoBlowup.ChartC1.sigmaFn_lin'
#print axioms ThermoBlowup.ChartC1.sigma_src
#print axioms ThermoBlowup.ChartC1.chart_part2H
#print axioms ThermoBlowup.ChartC1.chart_part2
-- DatumFields: the cut fields at the initial datum: V₀ = z + ω with a tail ω smaller than every power of P
#print axioms ThermoBlowup.Datum.datum_raw
#print axioms ThermoBlowup.Datum.datum_cut
#print axioms ThermoBlowup.Datum.inL2_of_meas
#print axioms ThermoBlowup.Datum.tail_norm
#print axioms ThermoBlowup.Datum.ev_Xi
#print axioms ThermoBlowup.Datum.qTheta
#print axioms ThermoBlowup.Datum.cutoff_dil_bound
#print axioms ThermoBlowup.Datum.tail_small
-- DatumPhase: Proposition rc9:chart (b): ∂_hG ≥ 1/2 at the datum
#print axioms ThermoBlowup.Datum.ev_deltaScale
#print axioms ThermoBlowup.Datum.sigma_bound
#print axioms ThermoBlowup.Datum.epsStar_le
#print axioms ThermoBlowup.Datum.familyZ_smooth
#print axioms ThermoBlowup.Datum.inL2_of_compact
#print axioms ThermoBlowup.Datum.familyZ_inL2
#print axioms ThermoBlowup.Datum.L2a.integrable
#print axioms ThermoBlowup.Datum.x2_add
#print axioms ThermoBlowup.Datum.x2_mono
#print axioms ThermoBlowup.Datum.datum_dil
#print axioms ThermoBlowup.Datum.datum_norms
#print axioms ThermoBlowup.Datum.datum_transversality
-- FinalChart: Proposition rc9:chart for the final family, from Lemma uc8:familylemma
#print axioms ThermoBlowup.Dyn.Final.rc9_chart_part_a_final
#print axioms ThermoBlowup.Dyn.Final.rc9_chart_of_repaired
#print axioms ThermoBlowup.Dyn.Final.chartInputs_final
#print axioms ThermoBlowup.Dyn.Final.rc9_chart_final
-- ContFields: Proposition rc9:cont: joint continuity of the columns; the denominator of the chart speed does not vanish
#print axioms ThermoBlowup.ChartC1.dom0EvU_le
#print axioms ThermoBlowup.ChartC1.joint_of_curve
#print axioms ThermoBlowup.ChartC1.columns_joint
#print axioms ThermoBlowup.ChartC1.den_ne
-- ContInputs: Proposition rc9:cont for the restriction of a named smooth family to large parameters
#print axioms ThermoBlowup.ChartC1.cont_map
#print axioms ThermoBlowup.ChartC1.cont_transfer
#print axioms ThermoBlowup.ChartC1.cont_transfer_x
#print axioms ThermoBlowup.ChartC1.ev_transfer
#print axioms ThermoBlowup.ChartC1.c1_along
#print axioms ThermoBlowup.ChartC1.psi_rem
#print axioms ThermoBlowup.ChartC1.cont_part2
#print axioms ThermoBlowup.ChartC1.dite_two
#print axioms ThermoBlowup.ChartC1.traj_restrict
#print axioms ThermoBlowup.ChartC1.contInputs_restrict
#print axioms ThermoBlowup.ChartC1.rc9_cont_restrict
#print axioms ThermoBlowup.ChartC1.speed_cont
-- FinalCont: Proposition rc9:cont for the final family
#print axioms ThermoBlowup.Dyn.Final.FinalData.restrict_β₁
#print axioms ThermoBlowup.Dyn.Final.FinalData.restrict_PF
#print axioms ThermoBlowup.Dyn.Final.rc9_cont_final
-- FinalAssembly: Theorem A from the remaining statements on the final family
#print axioms ThermoBlowup.Dyn.Final.partVII_of_remaining
#print axioms ThermoBlowup.Dyn.Final.partVII_input
#print axioms ThermoBlowup.Dyn.Final.rc9_main_of_remaining
#print axioms ThermoBlowup.Dyn.Final.paperResults_of_remaining
#print axioms ThermoBlowup.Dyn.Final.theoremA_of_remaining
#print axioms ThermoBlowup.Dyn.Final.evo_vanishing_of_remaining
-- InitRegions: Proposition rc9:initialstate: the reaction nonlinearity on the cold side, on the strip and on the hot side
#print axioms ThermoBlowup.Datum.law_add
#print axioms ThermoBlowup.Datum.law_upper
#print axioms ThermoBlowup.Datum.nl_strip
#print axioms ThermoBlowup.Datum.nl_coarse
#print axioms ThermoBlowup.Datum.exp_cut
#print axioms ThermoBlowup.Datum.ev_cold_region
#print axioms ThermoBlowup.Datum.ev_strip_region
#print axioms ThermoBlowup.Datum.ev_hot_region
#print axioms ThermoBlowup.Datum.ev_B_upper
-- InitNonlin: Proposition rc9:initialstate: the nonlinear part at the datum, ‖𝒩‖_{X²} ≤ N(a)P(Δ² + B⁻¹) + P⁻²
#print axioms ThermoBlowup.Datum.nl_region_cold
#print axioms ThermoBlowup.Datum.nl_region_strip
#print axioms ThermoBlowup.Datum.nl_region_hot
#print axioms ThermoBlowup.Datum.datum_point
#print axioms ThermoBlowup.Datum.strip_norm
#print axioms ThermoBlowup.Datum.nonlin_eq
#print axioms ThermoBlowup.Datum.datum_nonlin
-- InitRows: Proposition rc9:initialstate: the row σ̇ is bounded by N(a) on X²
#print axioms ThermoBlowup.Datum.ellDot_bound_strip
#print axioms ThermoBlowup.Datum.pinWeight_norm
#print axioms ThermoBlowup.Datum.pinCLM_norm
#print axioms ThermoBlowup.Datum.pinH_norm
#print axioms ThermoBlowup.Datum.sigmaDot_formula
#print axioms ThermoBlowup.Datum.central_strip
#print axioms ThermoBlowup.Datum.sigmaDot_bound
-- InitCutoff: Proposition rc9:initialstate: the commutator of the physical cutoff at the datum is smaller than every power of P
#print axioms ThermoBlowup.Datum.cutoff_derivs
#print axioms ThermoBlowup.Datum.comm_small
-- InitPhaseA: Proposition rc9:initialstate: B⁻¹, μ, P⁻¹ against Δ; the chart speed and the central eigenvalues
#print axioms ThermoBlowup.Datum.posPoly_coeff0_le_eval
#print axioms ThermoBlowup.Datum.ev_Binv
#print axioms ThermoBlowup.Datum.ev_mu_delta
#print axioms ThermoBlowup.Datum.ev_Pinv_delta
#print axioms ThermoBlowup.Datum.ev_speed
#print axioms ThermoBlowup.Datum.ev_central_eig
-- InitPhaseB: Proposition rc9:initialstate: the right-hand side 𝔥⁰ of the phase equation as a function of the chart state
#print axioms ThermoBlowup.Datum.l2_zero
#print axioms ThermoBlowup.Datum.l2_add
#print axioms ThermoBlowup.Datum.l2_smul
#print axioms ThermoBlowup.Datum.XB.add
#print axioms ThermoBlowup.Datum.XB.smul
#print axioms ThermoBlowup.Datum.XB.bdd
#print axioms ThermoBlowup.Datum.XB.fst
#print axioms ThermoBlowup.Datum.XB.mono
#print axioms ThermoBlowup.Datum.XB.congr
#print axioms ThermoBlowup.Datum.XB.nonneg
#print axioms ThermoBlowup.Datum.rhs_eq
#print axioms ThermoBlowup.Datum.rhsSt_congr
-- InitPhaseC: Proposition rc9:initialstate: the arithmetic of the seven terms of 𝔥⁰
#print axioms ThermoBlowup.Datum.rhs_arith
-- InitPhaseD: Proposition rc9:initialstate: the source of 𝔥⁰ at the datum in X²
#print axioms ThermoBlowup.Datum.rawZu_cont
#print axioms ThermoBlowup.Datum.rawZv_cont
#print axioms ThermoBlowup.Datum.datum_comm
#print axioms ThermoBlowup.Datum.datum_src
-- InitPhaseE: Proposition rc9:initialstate: 𝔥⁰(y₀) = o(Δ₀)
#print axioms ThermoBlowup.Datum.ev_kappa
#print axioms ThermoBlowup.Datum.datum_rhs
-- InitPhaseF: Proposition rc9:initialstate: the phase equation at s = 0 for an arbitrary chart trajectory of the datum
#print axioms ThermoBlowup.Datum.state_congr
#print axioms ThermoBlowup.Datum.st_subst
#print axioms ThermoBlowup.Datum.phase_at_zero
-- InitNormA: Proposition rc9:initialstate: the observation norm Y₀ for continuous pairs
#print axioms ThermoBlowup.Datum.YB.bdd
#print axioms ThermoBlowup.Datum.l2_int
#print axioms ThermoBlowup.Datum.YB.add
#print axioms ThermoBlowup.Datum.YB.smul
#print axioms ThermoBlowup.Datum.YB.mono
#print axioms ThermoBlowup.Datum.YB.of_strip
-- InitNormB: Proposition rc9:initialstate: the norms of the unstable columns of the final family
#print axioms ThermoBlowup.Datum.bigCuts
#print axioms ThermoBlowup.Datum.frameVarpi_frame2_le
#print axioms ThermoBlowup.Datum.ev_columns
-- InitNormC: Proposition rc9:initialstate: the remainder u₀ = U₀ − Σα_iφ_i of the datum on the observation strip
#print axioms ThermoBlowup.Datum.ev_sqrtP_delta
#print axioms ThermoBlowup.Datum.alpha_scale
#print axioms ThermoBlowup.Datum.datum_strip
-- InitNormD: Proposition rc9:initialstate: negligible fields at their own scale
#print axioms ThermoBlowup.Datum.ev_strip_le
#print axioms ThermoBlowup.Datum.sqrtE_l2
#print axioms ThermoBlowup.Datum.ev_negl
-- InitNormE: Proposition rc9:initialstate: the error part Qu₀ − ℓ(Qu₀)F_a in Y₀
#print axioms ThermoBlowup.Datum.l2_congr
#print axioms ThermoBlowup.Datum.strip_le_y0
#print axioms ThermoBlowup.Datum.datum_err
-- InitNormF: Proposition rc9:initialstate: ‖W₀‖_{Y₀} ≤ Δ₀/8 and ‖R₀‖_{X²} ≤ ½𝒮₀ at the datum
#print axioms ThermoBlowup.Datum.decomp_alg
#print axioms ThermoBlowup.Datum.decomp_alg2
#print axioms ThermoBlowup.Datum.datum_decomp
#print axioms ThermoBlowup.Datum.y0_arith
#print axioms ThermoBlowup.Datum.x2_arith
#print axioms ThermoBlowup.Datum.datum_WR
-- FinalInit: Proposition rc9:initialstate for the final family, from Lemma uc8:familylemma
#print axioms ThermoBlowup.Dyn.Final.initialStateInputs_final
#print axioms ThermoBlowup.Dyn.Final.rc9_initialstate_final
-- FinA1 (Helper B, round 12): Lemmas fimiv7:rawX and fimiv7:Farow for the final family
#print axioms ThermoBlowup.Dyn.Final.A.memLp_complex_of_real
#print axioms ThermoBlowup.Dyn.Final.A.isPrepFinite_of_poly
#print axioms ThermoBlowup.Dyn.Final.A.isPrepFinite_of_bdd_support
#print axioms ThermoBlowup.Dyn.Final.A.centralspacev4_Fa_rows_final
#print axioms ThermoBlowup.Dyn.Final.A.central_row_bounds_final_proved
#print axioms ThermoBlowup.Dyn.Final.A.interior_parts34_final
#print axioms ThermoBlowup.Dyn.Final.A.strict_memLp_half_of_final
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_rawX_of_compat''
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_rawX_final
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_Farow_of_kernelWindow
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_Farow_final
-- FinA2a (Helper B, round 12): Lemma fimiv7:projected and Proposition fimiv7:unstableODE for the final family
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_projected_of_final
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_unstableODE_of_final
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_projected_final
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_unstableODE_final
-- FinA2b (Helper B, round 12): Lemma fimiv7:pair for the final family
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_pair_of_final
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_pair_final
-- FinA3_burn (Helper B, round 12): a coarse bound of the burning density in X
#print axioms ThermoBlowup.Dyn.Final.A.burnDensity_xNorm_coarse
-- FinA3a (Helper B, round 12): Lemma fimiv7:phase, the exact phase equations
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_phase_part1_final
-- FinA3a2 (Helper B, round 12): Lemma fimiv7:phase, the estimates of the terms of 𝔥
#print axioms ThermoBlowup.Dyn.Final.A.phase_finish_on_Icc
#print axioms ThermoBlowup.Dyn.Final.A.phase_comm_numeric_bound
#print axioms ThermoBlowup.Dyn.Final.A.phase_combine_abs11
-- FinA3b (Helper B, round 12): Lemma fimiv7:phase for the final family and cuts with K_in large
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_phase_of_final
-- FinA3c (Helper B, round 12): Lemma fimiv7:phase for the final family
#print axioms ThermoBlowup.Dyn.Final.A.strict_aug_memLp_half_of_final
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_phase_final_of_Kin
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_phase_final
-- FinA4 (Helper B, round 12): the common estimate of a prepared row and its projection
#print axioms ThermoBlowup.Dyn.Final.A.isPrepFinite_of_poly'
#print axioms ThermoBlowup.Dyn.Final.A.prepared_row_with_proj_bound_final
#print axioms ThermoBlowup.Dyn.Final.A.prepared_row_with_proj_bound_final_le4
-- FinA5a (Helper B, round 12): source table fimiv7:tab-sources, rows A1–A4
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_A1_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_A2a_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_A2b_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_A3_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_A4_final
-- FinA5b (Helper B, round 12): source table fimiv7:tab-sources, rows A6–A9, B1, B2
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_A6_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_A7_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_A8_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_A9_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_rows_B_final
-- FinA6a (Helper B, round 12): source table fimiv7:tab-sources, rows C1–C3
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_C1_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_C2_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_C3_final
-- FinA6b (Helper B, round 12): source table fimiv7:tab-sources, rows C4, C5, D
#print axioms ThermoBlowup.Dyn.Final.A.interior_rows_C4_C5_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_row_D_final
-- FinA7a1 (Helper B, round 12): the interior source with the initial weight J: measurability and bounds
#print axioms ThermoBlowup.Dyn.Final.A.toH2_add_of_memLp
#print axioms ThermoBlowup.Dyn.Final.A.toH2_smul_of_memLp
#print axioms ThermoBlowup.Dyn.Final.A.toH2_finset_sum_of_memLp
#print axioms ThermoBlowup.Dyn.Final.A.psiFn_finset_sum_of_memLp
#print axioms ThermoBlowup.Dyn.Final.A.memLp_of_poly_bound_pos
#print axioms ThermoBlowup.Dyn.Final.A.toH2_norm_le_of_poly_bound
#print axioms ThermoBlowup.Dyn.Final.A.interior_groupA_facts_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_HJ_meas_bd_final
-- FinA7a2 (Helper B, round 12): the interior source as the sum of the rows of the table
#print axioms ThermoBlowup.Dyn.Final.A.interior_HJ_sum_eq_final
#print axioms ThermoBlowup.Dyn.Final.A.interior_HJ_decomposition_final
-- FinA7b (Helper B, round 12): Theorem fimiv7:interior from the rows of the source table
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_interior_final_of
-- FinA7c (Helper B, round 12): Theorem fimiv7:interior for the final family
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_interior_final_of_kernelWindow
#print axioms ThermoBlowup.Dyn.Final.A.fimiv7_interior_final
-- FinA8a (Helper B, round 12): the sharp ambient estimate of a prepared row
#print axioms ThermoBlowup.Dyn.Final.A.prepared_row_sharpX_bound_static
-- FinA8b (Helper B, round 12): sharp ambient rows A1–A4
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_row_A2b_static
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_row_A3_static
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_row_A4_static
-- FinA8c (Helper B, round 12): sharp ambient rows A6–A9, B1, B2
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_row_A8_static
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_row_A9_static
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_rows_B_static
-- FinA8d (Helper B, round 12): sharp ambient rows C2, C3
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_row_C2_static
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_row_C3_static
-- FinA8e (Helper B, round 12): sharp ambient rows C4, C5, D
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_rows_C4_C5_static
#print axioms ThermoBlowup.Dyn.Final.A.sharpX_row_D_static
-- FinA8f1 (Helper B, round 12): the interior source with the initial weight in the ambient norm: measurability and bounds
#print axioms ThermoBlowup.Dyn.Final.A.SharpBridge.toH2_add_of_memLp
#print axioms ThermoBlowup.Dyn.Final.A.SharpBridge.toH2_smul_of_memLp
#print axioms ThermoBlowup.Dyn.Final.A.SharpBridge.toH2_finset_sum_of_memLp
#print axioms ThermoBlowup.Dyn.Final.A.SharpBridge.psiFn_finset_sum_of_memLp
#print axioms ThermoBlowup.Dyn.Final.A.SharpBridge.memLp_of_poly_bound_pos
#print axioms ThermoBlowup.Dyn.Final.A.SharpBridge.toH2_norm_le_of_poly_bound
-- FinA8f2 (Helper B, round 12): the interior source in the ambient norm as the sum of the rows
#print axioms ThermoBlowup.Dyn.Final.A.SharpBridge.sharpX_HJ_decomposition_static
-- FinA8g (Helper B, round 12): the sharp ambient estimate of the interior term
#print axioms ThermoBlowup.Dyn.Final.A.trajsourcev6_sharpX_part1_of_static
-- FinA8h (Helper B, round 12): the sharp ambient estimate of the interior term for the final family
#print axioms ThermoBlowup.Dyn.Final.A.trajsourcev6_sharpX_final_of_static
#print axioms ThermoBlowup.Dyn.Final.A.trajsourcev6_sharpX_final_of_kernelWindow_all
#print axioms ThermoBlowup.Dyn.Final.A.trajsourcev6_sharpX_final_proved_all
-- FinB1a (Helper B, round 12): Lemma uc8:centralODE for the final family
#print axioms ThermoBlowup.Dyn.Final.B.uc8_centralODE_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_centralODE_final
-- FinB1b (Helper B, round 12): continuity of the central coefficients and the bounds of their forcing terms
#print axioms ThermoBlowup.Dyn.Final.B.modeQ_continuousOn_final
#print axioms ThermoBlowup.Dyn.Final.B.central_forcing_terms_bound_final
-- FinB1c (Helper B, round 12): Proposition uc8:weak for the final family
#print axioms ThermoBlowup.Dyn.Final.B.uc8_weak_final_of
#print axioms ThermoBlowup.Dyn.Final.B.sourceGU_cont_env_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_weak_final
-- FinB1d (Helper B, round 12): Proposition uc8:amp for the final family
#print axioms ThermoBlowup.Dyn.Final.B.uc8_amp_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_amp_final
-- FinB2 (Helper B, round 12): Lemma uc8:familylemma for the final family; uc8:fastcol, uc8:pinned
#print axioms ThermoBlowup.Dyn.Final.B.uc8_fastcol_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_pinned_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_familylemma_final_of_cutsK2
#print axioms ThermoBlowup.Dyn.Final.B.uc8_familylemma_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_familylemma_proved_of_cutsK2
#print axioms ThermoBlowup.Dyn.Final.B.uc8_familylemma_proved
-- FinB2a (Helper B, round 12): Lemma uc8:familylemma from the column estimates
#print axioms ThermoBlowup.Dyn.Final.B.uc8_familylemma_final_of
-- FinB3a (Helper B, round 12): Lemma uc8:fast for the final family
#print axioms ThermoBlowup.Dyn.Final.B.fasttransferv4_contour_boundedM_final_proved
#print axioms ThermoBlowup.Dyn.Final.B.uc8_fast_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_fast_continuous_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_fast_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_fast_continuous_final
-- FinB3b (Helper B, round 12): Proposition uc8:E3frame for the final family
#print axioms ThermoBlowup.Dyn.Final.B.uc8_E3frame_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_E3frame_continuous_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_E3frame_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_E3frame_continuous_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_E3frame_final_at_kernelEpsStar
-- FinB3c (Helper B, round 12): Lemma uc8:kappa for the final family
#print axioms ThermoBlowup.Dyn.Final.B.uc8_kappa_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_kappa_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_kappa_final_at_kernelEpsStar
-- FinB4a (Helper B, round 12): the unstable rows as functions of the parameter; Lemma uc8:exactODE for the final family
#print axioms ThermoBlowup.Dyn.Final.B.unstableparamv4_rows_at_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_exactODE_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_exactODE_final_at
#print axioms ThermoBlowup.Dyn.Final.B.uc8_exactODE_final
-- FinB4b (Helper B, round 12): Proposition uc8:forcing for the final family
#print axioms ThermoBlowup.Dyn.Final.B.uc8_forcing_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_forcing_final_at
#print axioms ThermoBlowup.Dyn.Final.B.uc8_forcing_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_forcing_final_at_kernelEpsStar
-- FinB4b0 (Helper B, round 12): Proposition uc8:forcing, common estimates
#print axioms ThermoBlowup.Dyn.Final.B.psiFn_sourceGU_split_b4
#print axioms ThermoBlowup.Dyn.Final.B.forcing_p32_prep_bounds_b4
#print axioms ThermoBlowup.Dyn.Final.B.forcing_frame_combine_b4
-- FinB4b1 (Helper B, round 12): Proposition uc8:forcing, the frame coordinates
#print axioms ThermoBlowup.Dyn.Final.B.uc8_forcing_frame_core
-- FinB4b2 (Helper B, round 12): Proposition uc8:forcing, the fast coordinate
#print axioms ThermoBlowup.Dyn.Final.B.uc8_forcing_fast_core
-- FinB4c (Helper B, round 12): Theorem uc8:outgoing for the final family
#print axioms ThermoBlowup.Dyn.Final.B.uc8_outgoing_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_outgoing_final_at
#print axioms ThermoBlowup.Dyn.Final.B.uc8_outgoing_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_outgoing_final_at_kernelEpsStar
-- FinB5a (Helper B, round 12): Proposition ct17:causal for the final family
#print axioms ThermoBlowup.Dyn.Final.B.ct17_causal_part1_final
#print axioms ThermoBlowup.Dyn.Final.B.ct17_causal_final_of
#print axioms ThermoBlowup.Dyn.Final.B.ct17_causal_final
#print axioms ThermoBlowup.Dyn.Final.B.ct17_causal_final_at_kernelEpsStar
-- FinB5b (Helper B, round 12): Theorem uc8:ambient for the final family
#print axioms ThermoBlowup.Dyn.Final.B.uc8_ambient_final_of
#print axioms ThermoBlowup.Dyn.Final.B.uc8_ambient_final_at
#print axioms ThermoBlowup.Dyn.Final.B.uc8_ambient_final
#print axioms ThermoBlowup.Dyn.Final.B.uc8_ambient_final_at_kernelEpsStar
-- FinB5b1 (Helper B, round 12): Theorem uc8:ambient, auxiliary estimates
#print axioms ThermoBlowup.Dyn.Final.B.AmbHelpers.memLp_ouMeasure_of_le
#print axioms ThermoBlowup.Dyn.Final.B.AmbHelpers.memLp_of_contOn_poly
-- FinB5b2 (Helper B, round 12): Theorem uc8:ambient from the interior estimate and the initial layer
#print axioms ThermoBlowup.Dyn.Final.B.uc8_ambient_final_core
-- FinC1 (Helper B, round 12): Theorem centralpinv4:theorem, Proposition filteredprepv6:compatibility and Theorem filteredprepv6:theorem for the final family; the initial slice of the data
#print axioms ThermoBlowup.Dyn.Final.C.centralpinv4_theorem_all_flip
#print axioms ThermoBlowup.Dyn.Final.C.finalData_centralpinv4_theorem_all
#print axioms ThermoBlowup.Dyn.Final.C.finalData_filteredprepv6_compatibility
#print axioms ThermoBlowup.Dyn.Final.C.filteredprepv6_theorem_final_of
#print axioms ThermoBlowup.Dyn.Final.C.filteredprepv6_theorem_final
-- FinC2 (Helper B, round 12): Lemma fimiv7:cutprepared for the final family
#print axioms ThermoBlowup.Dyn.Final.C.fimiv7_cutprepared_final
-- FinC3 (Helper B, round 12): the static inputs and the initial slice of Theorem rc9:closure
#print axioms ThermoBlowup.Dyn.Final.C.coldtrajv5_depth_family_explicit_Kc
#print axioms ThermoBlowup.Dyn.Final.C.coldtrajv5_depth_chart_explicit_Kc
#print axioms ThermoBlowup.Dyn.Final.C.abs_familyH0_le_two_abs_b
#print axioms ThermoBlowup.Dyn.Final.C.deriv_zero_of_even
#print axioms ThermoBlowup.Dyn.Final.C.init_slice_bounds_of_adm
-- FinC4a (Helper B, round 12): Theorem rc9:closure: the hot regional comparisons (strip trace, exterior fuel)
#print axioms ThermoBlowup.Dyn.Final.C.chart_temperature_comparison_actual
-- FinC4b (Helper B, round 12): Theorem rc9:closure: the hot temperature barriers and gradients
#print axioms ThermoBlowup.Dyn.Final.C.hot_upper_barrier_chart
#print axioms ThermoBlowup.Dyn.Final.C.hot_lower_barrier_chart
-- FinC4c (Helper B, round 12): Theorem rc9:closure: the regional bootstrap
#print axioms ThermoBlowup.Dyn.Final.C.regional_barriers_of_adm
-- FinC4c1 (Helper B, round 12): Theorem rc9:closure: the cold gradient and the static part of (N1)–(N5)
#print axioms ThermoBlowup.Dyn.Final.C.coldtrajv5_depth_family_even_explicit_Kc
#print axioms ThermoBlowup.Dyn.Final.C.coldgradv5_physical_family_explicit_Kc
#print axioms ThermoBlowup.Dyn.Final.C.coldgradv5_gradient_chart_explicit_Kc
#print axioms ThermoBlowup.Dyn.Final.C.strip_bound_of_y0FnNorm
-- FinC5 (Helper B, round 12): Theorem rc9:closure: all regional inputs for the final family
#print axioms ThermoBlowup.Dyn.Final.C.closureInputs_final_of_hot
#print axioms ThermoBlowup.Dyn.Final.C.closureInputs_final_exists_Kin
-- FinC5a (Helper B, round 12): hot tails of the central columns and of F_a
#print axioms ThermoBlowup.Dyn.Final.C.centralspacev4_hot_flip
#print axioms ThermoBlowup.Dyn.Final.C.finalData_centralspacev4_hot
-- FinC5b (Helper B, round 12): algebraic identities of the filter, the hot tail (T3⁺) and the case s₁ = s₀
#print axioms ThermoBlowup.Dyn.Final.C.abs_k_le_of_gaugeG_zero
#print axioms ThermoBlowup.Dyn.Final.C.hot_tail_T3p_of_hot
-- FinC5c (Helper B, round 12): the bounds (T1), (T3), (T9) and (N1)–(N5) from the regional conclusions
#print axioms ThermoBlowup.Dyn.Final.C.init_slice_T1_T3_T9_at_s0
-- FinC6 (Helper B, round 12): Lemma rc9:tubeimplies for the final family
#print axioms ThermoBlowup.Dyn.Final.C.trackS_Sg_of_tubeImpliesInputs
#print axioms ThermoBlowup.Dyn.Final.C.rc9_tubeimplies_final_of_closure
#print axioms ThermoBlowup.Dyn.Final.C.rc9_tubeimplies_final_of_hot
#print axioms ThermoBlowup.Dyn.Final.C.rc9_tubeimplies_final_exists_Kin
#print axioms ThermoBlowup.Dyn.Final.C.rc9_tubeimplies_proved_of_hot
#print axioms ThermoBlowup.Dyn.Final.C.rc9_tubeimplies_proved_exists_Kin
-- FinC6a (Helper B, round 12): Theorem rc9:closure for the final family
#print axioms ThermoBlowup.Dyn.Final.C.rc9_closure_final_of_inputs
#print axioms ThermoBlowup.Dyn.Final.C.rc9_closure_final_of_hot
#print axioms ThermoBlowup.Dyn.Final.C.rc9_closure_final_exists_Kin
-- FinC6b (Helper B, round 12): Lemma rc9:tubeimplies: the gauge, the strip and the phase from the tube conditions
#print axioms ThermoBlowup.Dyn.Final.C.init_h_eq_familyH0_of_tube
-- FinD1 (Helper B, round 12): parabolic smoothing of gradients; the raw fields as C¹ curves along a chart trajectory
#print axioms ThermoBlowup.Dyn.Final.D.chart_scalars_of_chartCtx
#print axioms ThermoBlowup.Dyn.Final.D.cut_field_JC1_of_chartCtx
#print axioms ThermoBlowup.Dyn.Final.D.aug_field_curve_of_chartCtx
#print axioms ThermoBlowup.Dyn.Final.D.continuousWithinAt_toLpOU_of_dominated
#print axioms ThermoBlowup.Dyn.Final.D.cut_space_cont_of_chartCtx
-- FinD10 (Helper B, round 12): the sharp ambient estimate of the interior term for the final family
#print axioms ThermoBlowup.Dyn.Final.D.trajsourcev6_sharpX_final_of
#print axioms ThermoBlowup.Dyn.Final.D.trajsourcev6_sharpX_final_of_kernelWindow
#print axioms ThermoBlowup.Dyn.Final.D.trajsourcev6_sharpX_final_exists_cut_of_kernelWindow
#print axioms ThermoBlowup.Dyn.Final.D.trajsourcev6_sharpX_final_proved
#print axioms ThermoBlowup.Dyn.Final.D.trajsourcev6_sharpX_final_exists_cut_proved
-- FinD2 (Helper B, round 12): the modes as C¹ curves in Gaussian spaces
#print axioms ThermoBlowup.Dyn.Final.D.modeQ_C1_of_chartCtx
-- FinD3 (Helper B, round 12): the classical Duhamel representation of the augmented system; fimiv7:unstableODE
#print axioms ThermoBlowup.Dyn.Final.D.pinH_toX2_of_memLp
#print axioms ThermoBlowup.Dyn.Final.D.ellCLM_toX2_of_memLp
#print axioms ThermoBlowup.Dyn.Final.D.toLpOU_eq_of_ae_pos
-- FinD4 (Helper B, round 12): the Duhamel representation: the equation, the domain and the continuity of the source
#print axioms ThermoBlowup.Dyn.Final.D.aug_classical_duhamel_step14_gen
-- FinD5 (Helper B, round 12): the Duhamel representation: causal integrability
#print axioms ThermoBlowup.Dyn.Final.D.aug_classical_duhamel_proved
#print axioms ThermoBlowup.Dyn.Final.D.fimiv7_unstableODE_proved
-- FinD6 (Helper B, round 12): continuity of the localized field in the ambient norm on closed intervals
#print axioms ThermoBlowup.Dyn.Final.D.stripSet_eq_Icc_of_cutPoint_nonneg
#print axioms ThermoBlowup.Dyn.Final.D.cutPoint_neg_nonneg_of_large_P
#print axioms ThermoBlowup.Dyn.Final.D.continuousOn_integral_gw_of_joint_cont
#print axioms ThermoBlowup.Dyn.Final.D.trajsourcev6_sharpX_part2_gen
#print axioms ThermoBlowup.Dyn.Final.D.trajsourcev6_sharpX_part2_proved
-- FinD7 (Helper B, round 12): the sharp ambient estimate: the core estimate under the sharp tube
#print axioms ThermoBlowup.Dyn.Final.D.causalKernel_eq_splitKernel_of_le
#print axioms ThermoBlowup.Dyn.Final.D.recip_le_one_of_coeff0_ge_one
#print axioms ThermoBlowup.Dyn.Final.D.cutPoint_Kin_le_Kout_of_ratio_le_two
-- FinD8a (Helper B, round 12): the sharp ambient estimate along the causal rows A1–A4
#print axioms ThermoBlowup.Dyn.Final.D.cutPoint_Kin_nonneg_of_P8
#print axioms ThermoBlowup.Dyn.Final.D.setIntegral_fst_norm_le_of_eqOn
-- FinD8b (Helper B, round 12): the sharp ambient estimate along the causal rows A6–A9, B1, B2
#print axioms ThermoBlowup.Dyn.Final.D.sharpX_row_A8
#print axioms ThermoBlowup.Dyn.Final.D.sharpX_row_A9
#print axioms ThermoBlowup.Dyn.Final.D.sharpX_rows_B
-- FinD9a (Helper B, round 12): the sharp ambient estimate along the causal rows C1–C3
#print axioms ThermoBlowup.Dyn.Final.D.sharpX_row_C1
#print axioms ThermoBlowup.Dyn.Final.D.sharpX_row_C2
#print axioms ThermoBlowup.Dyn.Final.D.sharpX_row_C3
-- FinD9b (Helper B, round 12): the sharp ambient estimate along the causal rows C4, C5, D
#print axioms ThermoBlowup.Dyn.Final.D.sharpX_rows_C4_C5
#print axioms ThermoBlowup.Dyn.Final.D.sharpX_row_D
-- FinD9c (Helper B, round 12): the interior source as the sum of the rows, with a uniform ambient envelope
#print axioms ThermoBlowup.Dyn.Final.D.sum_fin16
#print axioms ThermoBlowup.Dyn.Final.D.sharpX_HJ_decomposition
-- FinD9d (Helper B, round 12): the sharp ambient estimate of the interior term from the rows
#print axioms ThermoBlowup.Dyn.Final.D.trajsourcev6_sharpX_part1_of
-- FinE1 (Helper B, round 12): profile asymptotics and joint C¹ regularity used for evo:terminal
#print axioms ThermoBlowup.Dyn.Final.E.hasFDerivAt_of_partial_cont
-- FinE2 (Helper B, round 12): heat kernel bounds, the fuel cap and the source budget for evo:terminal
#print axioms ThermoBlowup.Dyn.Final.E.global_fuel_bound_of_chart
-- FinE3 (Helper B, round 12): uniform boundedness of the temperature away from the origin and the terminal Duhamel formula
#print axioms ThermoBlowup.Dyn.Final.E.chart_gauge_of_centralPin
-- FinE4 (Helper B, round 12): the matching time s_r, the profile scales and the local fuel mass
#print axioms ThermoBlowup.Dyn.Final.E.lag_bound_of_chart
#print axioms ThermoBlowup.Dyn.Final.E.continuousOn_intervalIntegral_of_continuousOn
-- FinE5 (Helper B, round 12): the expansion of the terminal temperature (three pieces)
#print axioms ThermoBlowup.Dyn.Final.E.terminalInputs_of_centralPin
-- FinE6 (Helper B, round 12): Corollary evo:terminal for the final family
#print axioms ThermoBlowup.Dyn.Final.E.terminalInputs_final
#print axioms ThermoBlowup.Dyn.Final.E.evo_terminal_final
-- FinF1 (Helper B, round 12): shared facts on the profile and the smoothness of the columns of the data family
#print axioms ThermoBlowup.Dyn.Final.F.refA_refP_mono_final
#print axioms ThermoBlowup.Dyn.Final.F.eig_frame2_ge_final
#print axioms ThermoBlowup.Dyn.Final.F.frameVarpi_frame1_le_final
#print axioms ThermoBlowup.Dyn.Final.F.profF_nonneg_final
#print axioms ThermoBlowup.Dyn.Final.F.chi_contDiff_top_final
#print axioms ThermoBlowup.Dyn.Final.F.base_annulus_and_yh_bounds_final
#print axioms ThermoBlowup.Dyn.Final.F.poly_of_bdd_tail
#print axioms ThermoBlowup.Dyn.Final.F.polyC3Neumann_of_support
#print axioms ThermoBlowup.Dyn.Final.F.deriv_zero_of_zero_near_zero
#print axioms ThermoBlowup.Dyn.Final.F.PolyC3Neumann.mul_of_support_left
#print axioms ThermoBlowup.Dyn.Final.F.integrable_ouMeasure_of_ouW
#print axioms ThermoBlowup.Dyn.Final.F.memLp_poly_of_contOn
#print axioms ThermoBlowup.Dyn.Final.F.nice_and_ouRep_eq_of_poly
#print axioms ThermoBlowup.Dyn.Final.F.profile_and_modes_polyC3_final
#print axioms ThermoBlowup.Dyn.Final.F.integrableOn_sq_gw_of_poly
#print axioms ThermoBlowup.Dyn.Final.F.integrableOn_cross_gw_of_poly
-- FinF2 (Helper B, round 12): pointwise C² bounds of V_base and of the cut-off remainder
#print axioms ThermoBlowup.Dyn.Final.F.amp_pinCoeff_bound_final
#print axioms ThermoBlowup.Dyn.Final.F.fast_pinCoeff_bound_final
#print axioms ThermoBlowup.Dyn.Final.F.familyB0_small_final
#print axioms ThermoBlowup.Dyn.Final.F.vbase_C2_bounds_final
-- FinF2b (Helper B, round 12): sharp bounds of the four pinned remainders
#print axioms ThermoBlowup.Dyn.Final.F.varrho_C2_bounds_of_cutsK2
-- FinF3 (Helper B, round 12): Lemma rc9:negl for the final family
#print axioms ThermoBlowup.Dyn.Final.F.negl_core_of_cutsK2
#print axioms ThermoBlowup.Dyn.Final.F.neglInputs_of_cutsK2
#print axioms ThermoBlowup.Dyn.Final.F.neglInputs_final
#print axioms ThermoBlowup.Dyn.Final.F.rc9_negl_final
#print axioms ThermoBlowup.Dyn.Final.F.rc9_negl_proved
#print axioms ThermoBlowup.Dyn.Final.F.rc9_negl_of_cols_proved
-- FinF3a (Helper B, round 12): norms, pins and residuals of the central columns
#print axioms ThermoBlowup.Dyn.Final.F.sqrt_gw_le_rpow_of_H1
#print axioms ThermoBlowup.Dyn.Final.F.pinFnAt_eq_zero_of_support
#print axioms ThermoBlowup.Dyn.Final.F.pinFnAt_abs_le_of_pinCLM
#print axioms ThermoBlowup.Dyn.Final.F.central_mode_transfer_final
-- FinF3b (Helper B, round 12): the prepared norm of u₀
#print axioms ThermoBlowup.Dyn.Final.F.u0_negl_core_of_cutsK2
-- FinF4 (Helper B, round 12): the inputs of Theorem rc9:admissible; joint smoothness of the data in the parameters
#print axioms ThermoBlowup.Dyn.Final.F.contDiff_comp_abs_of_const_near_zero
#print axioms ThermoBlowup.Dyn.Final.F.familyF0_familyT0_contDiffOn_open
#print axioms ThermoBlowup.Dyn.Final.F.admissibleInputs_final_proved
-- FinF5 (Helper B, round 12): Theorem rc9:admissible for the final family
#print axioms ThermoBlowup.Dyn.Final.F.rc9_admissible_of_cols_final
#print axioms ThermoBlowup.Dyn.Final.F.rc9_admissible_final
#print axioms ThermoBlowup.Dyn.Final.F.rc9_admissible_final_of_famFinal
-- FinF5a (Helper B, round 12): Theorem rc9:admissible, auxiliary estimates
#print axioms ThermoBlowup.Dyn.Final.F.AdmHelpers.abs_le_one_of_Icc
-- FinG1 (Helper B, round 12): profile asymptotics, initial tails and the initial transversality ∂_hG ≥ ½
#print axioms ThermoBlowup.Dyn.Final.G.central_bounds_final
#print axioms ThermoBlowup.Dyn.Final.G.frame_and_fast_norms_final
#print axioms ThermoBlowup.Dyn.Final.G.initialState_part1_final
#print axioms ThermoBlowup.Dyn.Final.G.frameVarpi_rpow_le_final
#print axioms ThermoBlowup.Dyn.Final.G.alphaEpsStar_le_poly_final
#print axioms ThermoBlowup.Dyn.Final.G.memLp_ouMeasure_of_continuousOn_Ioi_bdd
#print axioms ThermoBlowup.Dyn.Final.G.chart_part3_transversality_final
-- FinG2 (Helper B, round 12): the exact chain rule along the chart and the phase equation
#print axioms ThermoBlowup.Dyn.Final.G.sigmaDotFn_eq_of_memLp_lt_pack
#print axioms ThermoBlowup.Dyn.Final.G.sigmaDotFn_eq_of_memLp_lt
#print axioms ThermoBlowup.Dyn.Final.G.chart_phase_eq_of_ChartOK_pack
#print axioms ThermoBlowup.Dyn.Final.G.chart_phase_eq_of_ChartOK
#print axioms ThermoBlowup.Dyn.Final.G.chart_part2c_pde_final
-- FinG3 (Helper B, round 12): Proposition rc9:chart for the final family
#print axioms ThermoBlowup.Dyn.Final.G.chartInputs_final_proved
#print axioms ThermoBlowup.Dyn.Final.G.rc9_chart_above_final
#print axioms ThermoBlowup.Dyn.Final.G.rc9_chart_final
-- FinG3a (Helper B, round 12): the chart flow on an open domain with parameters; Proposition rc9:chart above a threshold
#print axioms ThermoBlowup.Dyn.Final.G.rc9_chart_part_a_final_of
#print axioms ThermoBlowup.Dyn.Final.G.rc9_chart_above_of
-- FinG4 (Helper B, round 12): Proposition rc9:cont for the final family
#print axioms ThermoBlowup.Dyn.Final.G.rc9_cont_at_betaCont
#print axioms ThermoBlowup.Dyn.Final.G.rc9_cont_final
#print axioms ThermoBlowup.Dyn.Final.G.rc9_cont_s12_phiBeta_discontinuous_at_crit
-- FinG5 (Helper B, round 12): Proposition rc9:initialstate for the final family
#print axioms ThermoBlowup.Dyn.Final.G.initialState_part2ab_final
#print axioms ThermoBlowup.Dyn.Final.G.initialState_part2d_final
#print axioms ThermoBlowup.Dyn.Final.G.initialStateInputs_final
#print axioms ThermoBlowup.Dyn.Final.G.rc9_initialstate_final
#print axioms ThermoBlowup.Dyn.Final.G.rc9_initialstate_primed_final
-- FinG5a (Helper B, round 12): the adjoint dilation rows and the phase equation at the initial time
#print axioms ThermoBlowup.Dyn.Final.G.mem_ouDomain_of_free_pert
#print axioms ThermoBlowup.Dyn.Final.G.tendsto_toLpOU_of_bdd_right
#print axioms ThermoBlowup.Dyn.Final.G.central_Dstar_tendsto_final
#print axioms ThermoBlowup.Dyn.Final.G.init_phase_eq_at_zero_final
-- FinG5b (Helper B, round 12): auxiliary bounds for rc9:initialstate
#print axioms ThermoBlowup.Dyn.Final.G.pinX_phi_eq_ofReal
#print axioms ThermoBlowup.Dyn.Final.G.sigmaDotFn_bound_final
#print axioms ThermoBlowup.Dyn.Final.G.y0FnNorm_of_IsNegligible'_final
#print axioms ThermoBlowup.Dyn.Final.G.sigmaFn_faDot_bound_final
-- FinG5c (Helper B, round 12): the central pin of the initial nonlinearity
#print axioms ThermoBlowup.Dyn.Final.G.sigmaFn_nonlinExp_init_bound
-- FinK1 (Helper B, round 12): Theorem filteredkernelv4:theorem with one window for ν and all cuts
#print axioms ThermoBlowup.Dyn.Final.K.lt_one_add_five_of_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.lt_one_add_strip_of_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.lt_one_add_ub_of_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.lt_one_add_ab_of_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.lt_one_add_kern_of_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.filteredkernelv4_theorem_family_at_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.filteredkernelv4_theorem_family_unif
-- FinK10 (Helper B, round 12): Corollary trajsourcev6:difference for the final family
#print axioms ThermoBlowup.Dyn.Final.K.trajsourcev6_difference_final_of
#print axioms ThermoBlowup.Dyn.Final.K.trajsourcev6_difference_final
-- FinK11 (Helper B, round 12): Corollary fimiv7:allpairinterface for the final family
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_allpairinterface_final_of
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_allpairinterface_final
-- FinK2 (Helper B, round 12): the kernels of the filtered system and of the artificial operator with one window for ν
#print axioms ThermoBlowup.Dyn.Final.K.artificialv4_fullkernel_actual_at_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.artificialv4_fullkernel_actual_unif
-- FinK3 (Helper B, round 12): Theorem ordinarykernelv4:theorem with one window for ν
#print axioms ThermoBlowup.Dyn.Final.K.ordinarykernelv4_bands_actual_at_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.ordinarykernelv4_bands_actual_unif
#print axioms ThermoBlowup.Dyn.Final.K.ordinarykernelv4_pointwise_step
#print axioms ThermoBlowup.Dyn.Final.K.ordinarykernelv4_theorem_actual_at_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.ordinarykernelv4_theorem_actual_unif
-- FinK4 (Helper B, round 12): ordinarykernelv4:field, ambientkernelv4:theorem, artificialv4:impulse with one window for ν
#print axioms ThermoBlowup.Dyn.Final.K.ordinarykernelv4_field_actual_at_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.ordinarykernelv4_field_actual_unif
#print axioms ThermoBlowup.Dyn.Final.K.ambientkernelv4_theorem_actual_at_unifEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.ambientkernelv4_theorem_actual_unif
#print axioms ThermoBlowup.Dyn.Final.K.artificialv4_impulse_actual_unif
-- FinK5 (Helper B, round 12): transfer of the spectral and kernel statements to the final family; Lemma fimiv7:P32
#print axioms ThermoBlowup.Dyn.Final.K.flip_centralpinv4_theorem
#print axioms ThermoBlowup.Dyn.Final.K.flip_centralpinv4_theorem_all
#print axioms ThermoBlowup.Dyn.Final.K.flip_frozenallv4_eig_loc
#print axioms ThermoBlowup.Dyn.Final.K.flip_frozenallv4_five
#print axioms ThermoBlowup.Dyn.Final.K.flip_frozenallv4_kernel
#print axioms ThermoBlowup.Dyn.Final.K.flip_prelowv4_lambda2_asymp
#print axioms ThermoBlowup.Dyn.Final.K.flip_centralspacev4_hot
#print axioms ThermoBlowup.Dyn.Final.K.flip_prelowv4_circle_final
#print axioms ThermoBlowup.Dyn.Final.K.flip_allpairv4_burning_kernel
#print axioms ThermoBlowup.Dyn.Final.K.flip_allpairv4_kernel_final
#print axioms ThermoBlowup.Dyn.Final.K.flip_artificialv4_fullkernel_final
#print axioms ThermoBlowup.Dyn.Final.K.flip_artificialv4_opnorm_kernel
#print axioms ThermoBlowup.Dyn.Final.K.flip_artificialv4_fullkernel_VIIB
#print axioms ThermoBlowup.Dyn.Final.K.flip_qualHypQ_family
#print axioms ThermoBlowup.Dyn.Final.K.flip_qualHypQ'_family
#print axioms ThermoBlowup.Dyn.Final.K.flip_satisfies_hyp_family
#print axioms ThermoBlowup.Dyn.Final.K.flip_ct17_norms
#print axioms ThermoBlowup.Dyn.Final.K.centralpinv4_theorem_final
#print axioms ThermoBlowup.Dyn.Final.K.centralpinv4_theorem_all_final
#print axioms ThermoBlowup.Dyn.Final.K.frozenallv4_eig_loc_final
#print axioms ThermoBlowup.Dyn.Final.K.frozenallv4_five_final
#print axioms ThermoBlowup.Dyn.Final.K.prelowv4_lambda2_asymp_final
#print axioms ThermoBlowup.Dyn.Final.K.centralspacev4_hot_final
#print axioms ThermoBlowup.Dyn.Final.K.prelowv4_circle_final_proved
#print axioms ThermoBlowup.Dyn.Final.K.profileHypH1_H9_final
#print axioms ThermoBlowup.Dyn.Final.K.qualHypQ_final
#print axioms ThermoBlowup.Dyn.Final.K.qualHypQ'_final
#print axioms ThermoBlowup.Dyn.Final.K.isMainsecBound_final
#print axioms ThermoBlowup.Dyn.Final.K.profileMainsecBounds_final
#print axioms ThermoBlowup.Dyn.Final.K.satisfies_hyp_final
#print axioms ThermoBlowup.Dyn.Final.K.originInputs_final
#print axioms ThermoBlowup.Dyn.Final.K.filteredprepv6_pinned_final
#print axioms ThermoBlowup.Dyn.Final.K.filteredprepv6_pinned_exists_cut_final
#print axioms ThermoBlowup.Dyn.Final.K.filteredprepv6_columns_final
#print axioms ThermoBlowup.Dyn.Final.K.filteredprepv6_rawreserve_final
#print axioms ThermoBlowup.Dyn.Final.K.filteredprepv6_compatibility_final
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_P32_final
#print axioms ThermoBlowup.Dyn.Final.K.uc8_trick_final
#print axioms ThermoBlowup.Dyn.Final.K.uc8_laplace_final
#print axioms ThermoBlowup.Dyn.Final.K.evo_origin_final
#print axioms ThermoBlowup.Dyn.Final.K.ct17_norms_final
#print axioms ThermoBlowup.Dyn.Final.K.central_impulse_moments_final
-- FinK6 (Helper B, round 12): the frozen kernels of the final family, first part
#print axioms ThermoBlowup.Dyn.Final.K.kernelEpsStar_le_canon
#print axioms ThermoBlowup.Dyn.Final.K.lt_unif_of_kernelEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.lt_kern_of_kernelEpsStar
#print axioms ThermoBlowup.Dyn.Final.K.frozenallv4_kernel_final
#print axioms ThermoBlowup.Dyn.Final.K.artificialv4_fullkernel_VIIB_final
#print axioms ThermoBlowup.Dyn.Final.K.allpairv4_burning_kernel_final
#print axioms ThermoBlowup.Dyn.Final.K.artificialv4_opnorm_kernel_final
-- FinK7 (Helper B, round 12): the frozen kernels of the final family, second part: the kernel window
#print axioms ThermoBlowup.Dyn.Final.K.artificialv4_fullkernel_VIIA_final
#print axioms ThermoBlowup.Dyn.Final.K.allpairv4_kernel_VI5_final
#print axioms ThermoBlowup.Dyn.Final.K.ct17_moments_final_proved
#print axioms ThermoBlowup.Dyn.Final.K.ct17_negligible_final_proved
#print axioms ThermoBlowup.Dyn.Final.K.kernelWindow_proved
-- FinK8a (Helper B, round 12): Lemmas fimiv7:reduced, fimiv7:identification for the final family
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_reduced_final_of
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_identification_and_pointwise_final_of
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_identification_full_final_of
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_identification_final_of
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_reduced_final
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_identification_full_final
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_identification_final
-- FinK8b (Helper B, round 12): fimiv7:residues, fimiv7:lambda2, reactbridgev5:convolution, uc8:rawobs, uc8:Sj for the final family
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_residues_final_of
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_lambda2_final_of
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_lambda2_final
#print axioms ThermoBlowup.Dyn.Final.K.fimiv7_residues_final
#print axioms ThermoBlowup.Dyn.Final.K.reactbridgev5_convolution_gen_final
#print axioms ThermoBlowup.Dyn.Final.K.reactbridgev5_convolution_final
#print axioms ThermoBlowup.Dyn.Final.K.uc8_rawobs_final
#print axioms ThermoBlowup.Dyn.Final.K.uc8_Sj_final
-- FinK9 (Helper B, round 12): Theorem trajsourcev6:theorem for the final family
#print axioms ThermoBlowup.Dyn.Final.K.x2Norm_le_of_poly_env
#print axioms ThermoBlowup.Dyn.Final.K.memLp_ofReal_of_integrableOn_sq
#print axioms ThermoBlowup.Dyn.Final.K.toLpOU_ofReal_add
#print axioms ThermoBlowup.Dyn.Final.K.cutPoint_Kin_le_Kout_of_ratio
#print axioms ThermoBlowup.Dyn.Final.K.trajsourcev6_theorem_final_of
#print axioms ThermoBlowup.Dyn.Final.K.trajsourcev6_theorem_final
-- FinM1 (Helper B, round 12): the modes of the final family as functions: smoothness and curves
#print axioms ThermoBlowup.Dyn.Final.M.ae_Ioi_of_ae_ouMeasure
#print axioms ThermoBlowup.Dyn.Final.M.psi_toX2_eq_ofReal
#print axioms ThermoBlowup.Dyn.Final.M.psiDotFn_eq_of_memLp_lt
#print axioms ThermoBlowup.Dyn.Final.M.memLp_of_poly_meas
#print axioms ThermoBlowup.Dyn.Final.M.memLp_lt_of_poly
#print axioms ThermoBlowup.Dyn.Final.M.toX2_tendsto_of_poly
#print axioms ThermoBlowup.Dyn.Final.M.toX2_hasDerivAt_of_poly
-- FinM2 (Helper B, round 12): the chart rows and columns as C¹ functions of the chart variables
#print axioms ThermoBlowup.Dyn.Final.M.refl_contDiff_of_half
#print axioms ThermoBlowup.Dyn.Final.M.chart_fields_C1_final
#print axioms ThermoBlowup.Dyn.Final.M.chart_sigma_dPhase_final
#print axioms ThermoBlowup.Dyn.Final.M.cont_inputs_part1_final
#print axioms ThermoBlowup.Dyn.Final.M.cont_inputs_part2_final
-- FinM3 (Helper B, round 12): differentiability of the modes in β, pointwise
#print axioms ThermoBlowup.Dyn.Final.M.mode_classical_C1_final_proved
-- FinM4 (Helper B, round 12): the rows of centralgraphv4:rows for the final family
#print axioms ThermoBlowup.Dyn.Final.M.centralgraphv4_rows_final_pack
#print axioms ThermoBlowup.Dyn.Final.M.centralgraphv4_rows_final_proved
-- FinM5 (Helper B, round 12): the unstable rows as continuous functions of the parameter
#print axioms ThermoBlowup.Dyn.Final.M.unstableparamv4_rows_part1_pack
#print axioms ThermoBlowup.Dyn.Final.M.unstableparamv4_rows_part3_pack
#print axioms ThermoBlowup.Dyn.Final.M.unstableparamv4_rows_of_part2_pack
#print axioms ThermoBlowup.Dyn.Final.M.unstableparamv4_rows_part1_final
#print axioms ThermoBlowup.Dyn.Final.M.unstableparamv4_rows_part3_final
#print axioms ThermoBlowup.Dyn.Final.M.unstableparamv4_rows_of_part2
-- FinM6 (Helper B, round 12): Theorem fasttransferv4 (contour form) for the final family
#print axioms ThermoBlowup.Dyn.Final.M.fasttransferv4_contour_part3_pack
#print axioms ThermoBlowup.Dyn.Final.M.fasttransferv4_contour_final_of_S_pack
#print axioms ThermoBlowup.Dyn.Final.M.uc8_fast_gamma_part_of_supNorm
#print axioms ThermoBlowup.Dyn.Final.M.fasttransferv4_contour_final_of_S
-- FinM7 (Helper B, round 12): continuity of the central rows of F_a
#print axioms ThermoBlowup.Dyn.Final.M.centralspacev4_Fa_rows_cont_pack
#print axioms ThermoBlowup.Dyn.Final.M.centralspacev4_Fa_rows_of_static_pack
#print axioms ThermoBlowup.Dyn.Final.M.centralspacev4_Fa_rows_cont_final
#print axioms ThermoBlowup.Dyn.Final.M.centralspacev4_Fa_rows_of_static
-- FinM8 (Helper B, round 12): differentiability of the central rows
#print axioms ThermoBlowup.Dyn.Final.M.central_row_bounds_final_of_static_pack
#print axioms ThermoBlowup.Dyn.Final.M.central_row_bounds_diff_final
#print axioms ThermoBlowup.Dyn.Final.M.central_row_bounds_final_of_static
-- FinM9 (Helper B, round 12): joint measurability of the rows of the interior estimate
#print axioms ThermoBlowup.Dyn.Final.M.interior_parts34_part5_final
-- FinS1a (Helper B, round 12): the profile hypotheses (H1)–(H9), (Q) of Part VI for the final family
#print axioms ThermoBlowup.Dyn.Final.S.qualHypQ'_cont_final
#print axioms ThermoBlowup.Dyn.Final.S.qualHypQ_final
#print axioms ThermoBlowup.Dyn.Final.S.profile_H1_H9_Q_final
-- FinS1a0 (Helper B, round 12): the profile hypotheses (H1)–(H9), uniformly in the cuts
#print axioms ThermoBlowup.Dyn.Final.S.posPoly_eval_zero
#print axioms ThermoBlowup.Dyn.Final.S.posPoly_deg_le_maxPoly_right
#print axioms ThermoBlowup.Dyn.Final.S.canon_profileHypH1_H9_uniform
-- FinS1b (Helper B, round 12): the pairings of Section uc8:pinned for the final family
#print axioms ThermoBlowup.Dyn.Final.S.weak_row_family_hyp_sharp
#print axioms ThermoBlowup.Dyn.Final.S.memLp_of_pairD
#print axioms ThermoBlowup.Dyn.Final.S.t9Bound_of_pairD
#print axioms ThermoBlowup.Dyn.Final.S.uc8_pairings_PF_final
-- FinS1b0 (Helper B, round 12): the Gaussian norm of F_a and the bound of w₀ − 𝒲_h
#print axioms ThermoBlowup.Dyn.Final.S.integrableOn_one_add_pow_gw1
#print axioms ThermoBlowup.Dyn.Final.S.canon_x2Norm_refFa_le_sqrtP
#print axioms ThermoBlowup.Dyn.Final.S.canon_profW_sub_calW_bound
-- FinS1c (Helper B, round 12): the cut-off bound (K2) for the central columns
#print axioms ThermoBlowup.Dyn.Final.S.deriv_and_deriv2_of_pos
#print axioms ThermoBlowup.Dyn.Final.S.pinX_im_zero_of_real
#print axioms ThermoBlowup.Dyn.Final.S.cutsK2_final
-- FinS2a (Helper B, round 12): the fast projection on its contour and the parameter derivatives of the profile
#print axioms ThermoBlowup.Dyn.Final.S.fasttransferv4_contour_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.fasttransferv4_contour_final_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.fasttransferv4_contour_boundedM_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.fasttransferv4_contour_part1_final
#print axioms ThermoBlowup.Dyn.Final.S.fasttransferv4_contour_part2_final_proved
#print axioms ThermoBlowup.Dyn.Final.S.fasttransferv4_contour_part2_boundedM_proved
-- FinS2b (Helper B, round 12): bounds of the central rows, weighted profile norms, 𝓛F_a = 2aF_a + 2μF₀
#print axioms ThermoBlowup.Dyn.Final.S.fasttransferv4_contour_part4_final
#print axioms ThermoBlowup.Dyn.Final.S.fasttransferv4_contour_static_final
-- FinS3a (Helper B, round 12): the central rows as Gaussian densities with C¹ tails
#print axioms ThermoBlowup.Dyn.Final.S.central_row_bounds_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.central_row_kernel_final
#print axioms ThermoBlowup.Dyn.Final.S.central_row_bounds_part13_final
-- FinS3b (Helper B, round 12): the static bounds of the central rows
#print axioms ThermoBlowup.Dyn.Final.S.central_row_bounds_static_final
-- FinS3b0 (Helper B, round 12): the bound of the derivative of the pin row σ̇
#print axioms ThermoBlowup.Dyn.Final.S.sigmaDotFn_bound_final
-- FinS3c (Helper B, round 12): the static bounds of the rows on F_a
#print axioms ThermoBlowup.Dyn.Final.S.centralspacev4_Fa_rows_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.centralspacev4_Fa_rows_static_final
-- FinS4a (Helper B, round 12): the difference F_{a,t} − F_{a,s} in the prepared norm; coefficient bounds of the interior estimate
#print axioms ThermoBlowup.Dyn.Final.S.interior_parts34_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.geomprepv4_Fa_diff_and_x2
#print axioms ThermoBlowup.Dyn.Final.S.geomprepv4_Fa_diff_final
#print axioms ThermoBlowup.Dyn.Final.S.interior_parts34_part1_final
#print axioms ThermoBlowup.Dyn.Final.S.interior_parts34_part2_final
-- FinS4b (Helper B, round 12): prepared and global bounds of the projected derivatives of the central columns
#print axioms ThermoBlowup.Dyn.Final.S.projPhiDot_bounds_final
-- FinS4b0 (Helper B, round 12): the derivatives of the central modes
#print axioms ThermoBlowup.Dyn.Final.S.hasDerivAt_psiFn_of_memLp_lt
#print axioms ThermoBlowup.Dyn.Final.S.psiDotFn_bound_final
#print axioms ThermoBlowup.Dyn.Final.S.projPhiDot_eq_canon_Q0
-- FinS4c (Helper B, round 12): the static coefficient bounds of the interior estimate
#print axioms ThermoBlowup.Dyn.Final.S.interior_parts34_part3_static_final
#print axioms ThermoBlowup.Dyn.Final.S.interior_parts34_part4_final
-- FinS5a (Helper B, round 12): smoothness of the central columns, norms of the rows, continuity of Ṡ and Ḟ_a
#print axioms ThermoBlowup.Dyn.Final.S.phi_contDiff_top_final
#print axioms ThermoBlowup.Dyn.Final.S.psi_opNorm_bounds_final
-- FinS5b (Helper B, round 12): the unstable rows on the derivatives of the central columns
#print axioms ThermoBlowup.Dyn.Final.S.unstableparamv4_rows_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.unstableparamv4_rows_at_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.unstableparamv4_rows_part2_at_final
-- FinS6 (Helper B, round 12): the cut-off bound (K2) and the family columns on the annulus
#print axioms ThermoBlowup.Dyn.Final.S.uc8_family_base_annulus_final
-- FinS7a (Helper B, round 12): the pin of the initial state; integral lemmas
#print axioms ThermoBlowup.Dyn.Final.S.initialStateInputs_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.initialStateInputs_part1_final
#print axioms ThermoBlowup.Dyn.Final.S.tubeImpliesInputs_of_parts
#print axioms ThermoBlowup.Dyn.Final.S.integral_Ioi_eq_zero_of_hasDerivAt_zero
-- FinS7b (Helper B, round 12): the fuel weight of the filtered field from the tube conditions
#print axioms ThermoBlowup.Dyn.Final.S.tubeImpliesInputs_part1_final
-- FinS7b0 (Helper B, round 12): the amplitude mode in the tube conditions
#print axioms ThermoBlowup.Dyn.Final.S.tendsto_pow_mul_exp_neg_const
#print axioms ThermoBlowup.Dyn.Final.S.amp_mode_ident
-- FinS7b1 (Helper B, round 12): the elimination identity for the tube conditions
#print axioms ThermoBlowup.Dyn.Final.S.integrableOn_of_poly_gw1
-- FinStmt1 (Helper B, round 12): statements of trajsourcev6:theorem, trajsourcev6:difference, fimiv7:* with finite prepared norms; the kernel window KernelWindow
#print axioms ThermoBlowup.Dyn.Final.allpairv4_kernel_imp_final
#print axioms ThermoBlowup.Dyn.Final.trajsourcev6_theorem_gen_imp_final
#print axioms ThermoBlowup.Dyn.Final.trajsourcev6_difference_gen_imp_final
#print axioms ThermoBlowup.Dyn.Final.prelowv4_circle_imp_final
#print axioms ThermoBlowup.Dyn.Final.fimiv7_reduced_imp_final
#print axioms ThermoBlowup.Dyn.Final.artificialv4_fullkernel_imp_final
#print axioms ThermoBlowup.Dyn.Final.fimiv7_identification_full_final_imp
#print axioms ThermoBlowup.Dyn.Final.fimiv7_residues_imp_final
#print axioms ThermoBlowup.Dyn.Final.ct17_negligible_of_moments
#print axioms ThermoBlowup.Dyn.Final.KernelWindow.ct17Moments
#print axioms ThermoBlowup.Dyn.Final.KernelWindow.ct17Negl
-- FinStmt2 (Helper B, round 12): statements of uc8:*, rc9:* of Part VII with finite prepared norms (IsNegligible'), and of the regional closure
#print axioms ThermoBlowup.Dyn.Final.rc9_closure_final_imp
#print axioms ThermoBlowup.Dyn.Final.rc9_tubeimplies_final_imp
#print axioms ThermoBlowup.Dyn.Final.fimiv7_interior_imp_final
#print axioms ThermoBlowup.Dyn.Final.trajsourcev6_sharpX_imp_final
#print axioms ThermoBlowup.Dyn.Final.uc8_initial_imp_final
#print axioms ThermoBlowup.Dyn.Final.ct17_causal_imp_final
#print axioms ThermoBlowup.Dyn.Final.uc8_ambient_imp_final
#print axioms ThermoBlowup.Dyn.Final.rc9_negl_final_imp
#print axioms ThermoBlowup.Dyn.Final.uc8_familylemma_final_imp
#print axioms ThermoBlowup.Dyn.Final.rc9_initialstate_final_imp
-- FinT1 (Helper B, round 12): transfer between Gaussian spaces: differences of operators, projections and pins
#print axioms ThermoBlowup.Dyn.Final.T.ct17_memLp_domain_final
#print axioms ThermoBlowup.Dyn.Final.T.norm_sub_le_of_hasDerivAt_bound
#print axioms ThermoBlowup.Dyn.Final.T.abs_sub_le_of_hasDerivAt_bound
#print axioms ThermoBlowup.Dyn.Final.T.mono_of_hasDerivAt_nonneg
#print axioms ThermoBlowup.Dyn.Final.T.cutPoint_mono_of_near
#print axioms ThermoBlowup.Dyn.Final.T.cutPoint_pos_of_large
#print axioms ThermoBlowup.Dyn.Final.T.gw_mono_of_le
#print axioms ThermoBlowup.Dyn.Final.T.integrable_ouMeasure_of_gw
#print axioms ThermoBlowup.Dyn.Final.T.memLp_ouMeasure_of_gw
#print axioms ThermoBlowup.Dyn.Final.T.norm_toLpOU_of_poly
#print axioms ThermoBlowup.Dyn.Final.T.integrableOn_gw_half_of_poly
#print axioms ThermoBlowup.Dyn.Final.T.isPrepFinite_of_bounds
#print axioms ThermoBlowup.Dyn.Final.T.prepFnNorm_and_finite_of_parts
#print axioms ThermoBlowup.Dyn.Final.T.central_proj_transfer_family
#print axioms ThermoBlowup.Dyn.Final.T.pin_abs_bound_family
#print axioms ThermoBlowup.Dyn.Final.T.pin_diff_transfer_family
-- FinT2a (Helper B, round 12): transfer at nearby times: the filter column and the fast column
#print axioms ThermoBlowup.Dyn.Final.T.eqOn_Ici_of_ae_ouMeasure
#print axioms ThermoBlowup.Dyn.Final.T.isPrepFinite_and_prepFnNorm_of_preparedLow
#print axioms ThermoBlowup.Dyn.Final.T.measurable_abs_comp_of_continuousOn
#print axioms ThermoBlowup.Dyn.Final.T.measurable_profF_of_contOn
#print axioms ThermoBlowup.Dyn.Final.T.measurable_refFa_of_contOn
#print axioms ThermoBlowup.Dyn.Final.T.dilOp_memLp_of_classical
#print axioms ThermoBlowup.Dyn.Final.T.pinFnAt_refFa_eq_one_of_ne_zero
#print axioms ThermoBlowup.Dyn.Final.T.linOpPt_toX2_eq_of_linOp
#print axioms ThermoBlowup.Dyn.Final.T.hReact_bound_of_near
-- FinT2b (Helper B, round 12): transfer at nearby times: F_a and the fast column
#print axioms ThermoBlowup.Dyn.Final.T.ct17_transfer_near_F
#print axioms ThermoBlowup.Dyn.Final.T.ct17_transfer_near_fast
-- FinT2c (Helper B, round 12): transfer at nearby times: the frame columns
#print axioms ThermoBlowup.Dyn.Final.T.ct17_transfer_near_frame
-- FinT3 (Helper B, round 12): the transfer estimate of the initial layer at all times
#print axioms ThermoBlowup.Dyn.Final.T.artOp_diff_norm_le_of_classical
#print axioms ThermoBlowup.Dyn.Final.T.ct17_transfer_sep_all
#print axioms ThermoBlowup.Dyn.Final.T.ct17_transfer_diff_final
-- FinT4a (Helper B, round 12): Lemma uc8:initial from the transfer estimate and the kernel moments
#print axioms ThermoBlowup.Dyn.Final.T.uc8_initial_negligible_C_final_of
#print axioms ThermoBlowup.Dyn.Final.T.uc8_initial_uniform_final_of
-- FinT4b (Helper B, round 12): Lemma uc8:initial for the final family
#print axioms ThermoBlowup.Dyn.Final.T.ct17_norms_final
#print axioms ThermoBlowup.Dyn.Final.T.uc8_initial_final_of
#print axioms ThermoBlowup.Dyn.Final.T.uc8_initial_negligible_C_final
#print axioms ThermoBlowup.Dyn.Final.T.uc8_initial_uniform_final
#print axioms ThermoBlowup.Dyn.Final.T.uc8_initial_final
#print axioms ThermoBlowup.Dyn.Final.T.uc8_initial_negligible_C_final_at_kernelEpsStar
#print axioms ThermoBlowup.Dyn.Final.T.uc8_initial_uniform_final_at_kernelEpsStar
#print axioms ThermoBlowup.Dyn.Final.T.uc8_initial_final_at_kernelEpsStar
-- FinZ1 (Helper B, round 12): the weight of the pin, the physical equation, the cuts in the order of the paper
#print axioms ThermoBlowup.Dyn.Final.rc9_physical_proved
#print axioms ThermoBlowup.Dyn.Final.cutsData_le_Kout_of_div_eight_le_Kin
#print axioms ThermoBlowup.Dyn.Final.cutsData_kh_cut_of_hot_cut
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_H
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_Jsp
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_H0
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_Jf
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_R
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_Kminus
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_Kplus
#print axioms ThermoBlowup.Dyn.Final.le_mkCutsData_final_Kf
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_Kc_ge21
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_Kh_hot
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_Kh_cut
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_Kin_ge_pin
#print axioms ThermoBlowup.Dyn.Final.le_mkCutsData_final_Kin
#print axioms ThermoBlowup.Dyn.Final.mkCutsData_final_M_hot
#print axioms ThermoBlowup.Dyn.Final.le_mkCutsData_final_M
#print axioms ThermoBlowup.Dyn.Final.le_mkCutsData_final_K
-- FinZ2a (Helper B, round 12): the shooting argument of Theorem rc9:main from the statements of Part VII
#print axioms ThermoBlowup.Dyn.Final.shooting_family_of_final
-- FinZ2b (Helper B, round 12): PaperResults and Theorem A from the statements of Part VII
#print axioms ThermoBlowup.Dyn.Final.blowupFramework_of_finalPartVII
#print axioms ThermoBlowup.Dyn.Final.paperResults_of_finalPartVII
#print axioms ThermoBlowup.Dyn.Final.theoremA_of_finalPartVII
#print axioms ThermoBlowup.Dyn.Final.evo_vanishing_of_finalPartVII
#print axioms ThermoBlowup.Dyn.Final.sharpness_of_finalPartVII
#print axioms ThermoBlowup.Dyn.Final.intervals_of_finalPartVII
#print axioms ThermoBlowup.Dyn.Final.rc9_main_of_finalPartVII
-- FinZ3 (Helper B, round 12): the statements of Part VII for one family, one choice of the cuts and one cutoff
#print axioms ThermoBlowup.Dyn.Final.finalPartVII_and_origin_of_tracks
#print axioms ThermoBlowup.Dyn.Final.finalPartVIIAll_of_tracks
#print axioms ThermoBlowup.Dyn.Final.theoremA_of_tracks
#print axioms ThermoBlowup.Dyn.Final.rc9_main_of_tracks
#print axioms ThermoBlowup.Dyn.Final.evo_vanishing_of_tracks
#print axioms ThermoBlowup.Dyn.Final.sharpness_of_tracks
#print axioms ThermoBlowup.Dyn.Final.intervals_of_tracks
-- FinZ4 (Helper B, round 12): the statements of Part VII for the final family; uc8:outgoing, uc8:ambient
#print axioms ThermoBlowup.Dyn.Final.uc8_outgoing_of_tracks
#print axioms ThermoBlowup.Dyn.Final.uc8_ambient_of_tracks
#print axioms ThermoBlowup.Dyn.Final.finalPartVII_and_origin_proved
#print axioms ThermoBlowup.Dyn.Final.finalPartVIIAll_proved
#print axioms ThermoBlowup.Dyn.Final.paperResults_proved
#print axioms ThermoBlowup.Dyn.Final.theoremA_proved
#print axioms ThermoBlowup.Dyn.Final.rc9_main_proved
#print axioms ThermoBlowup.Dyn.Final.evo_vanishing_proved
#print axioms ThermoBlowup.Dyn.Final.sharpness_proved
#print axioms ThermoBlowup.Dyn.Final.intervals_proved
#print axioms ThermoBlowup.Dyn.Final.theoremA_of_integration
-- FinalSuppFarow: Lemma fimiv7:Farow: the inverse transforms of (fimiv7:Famultipliers)
#print axioms ThermoBlowup.Dyn.Final.twoSidedExp_transform
#print axioms ThermoBlowup.Dyn.Final.Famultipliers_inverse_transforms
-- FinalSuppPair: Lemma fimiv7:pair: the response integral of the pair source and its derivative
#print axioms ThermoBlowup.Dyn.Final.pairDefectE_bounded
#print axioms ThermoBlowup.Dyn.Final.hasDerivAt_exp_response
#print axioms ThermoBlowup.Dyn.Final.fimiv7_pair_response_final
-- FinalSuppP32: Lemma fimiv7:P32: the cost of a scalar multiplier of a prepared field
#print axioms ThermoBlowup.Dyn.Final.scalar_mul_row
#print axioms ThermoBlowup.Dyn.Final.scalar_prepared_cost
#print axioms ThermoBlowup.Dyn.Final.prepFnNorm_of_div
#print axioms ThermoBlowup.Dyn.Final.fimiv7_P32_cost_final
-- FinalSuppForcing: Proposition uc8:forcing: the factors ϑ_u, ϑ_f tend to zero
#print axioms ThermoBlowup.Dyn.Final.uc8_forcing_factors_small
#print axioms ThermoBlowup.Dyn.Final.uc8_forcing_factors_final
-- FinalSuppCausal: Proposition ct17:causal, parts (i) and (ii)
#print axioms ThermoBlowup.Dyn.Final.splitKernel_eq_causalKernel
#print axioms ThermoBlowup.Dyn.Final.causal_integral_le_split
#print axioms ThermoBlowup.Dyn.Final.PsiAug_central
#print axioms ThermoBlowup.Dyn.Final.PsiAug_pair
#print axioms ThermoBlowup.Dyn.Final.splitKernel_neg_of_stable
#print axioms ThermoBlowup.Dyn.Final.split_integral_eq_causal
-- FinalSuppCausal2: Proposition ct17:causal, part (iii): the causal integral of row A8
#print axioms ThermoBlowup.Dyn.Final.tail_convolution_bound
#print axioms ThermoBlowup.Dyn.Final.splitKernel_projComp
#print axioms ThermoBlowup.Dyn.Final.augYNorm_three_le
#print axioms ThermoBlowup.Dyn.Final.augYNorm_smul_eq
#print axioms ThermoBlowup.Dyn.Final.projected_kernel_moments
#print axioms ThermoBlowup.Dyn.Final.A8_causal_X_bound
#print axioms ThermoBlowup.Dyn.Final.causal_row_of_static
#print axioms ThermoBlowup.Dyn.Final.cutPoint_nonneg_of_large
#print axioms ThermoBlowup.Dyn.Final.unweight_moment
#print axioms ThermoBlowup.Dyn.Final.ct17_A8_causal_final
-- FinalSuppAmbient: Theorem uc8:ambient: the strict improvement of the tube constants
#print axioms ThermoBlowup.Dyn.Final.uc8_ambient_improved
-- FinalSuppTube: Lemma rc9:tubeimplies (b) with the constant 3/2; Proposition rc9:initialstate: (P1)–(P5) at s₀
#print axioms ThermoBlowup.Dyn.Final.tube_strip_bound
#print axioms ThermoBlowup.Dyn.Final.initial_tube_of_initialstate
-- FinalSuppChart: Proposition rc9:chart, part (a), for the final family
#print axioms ThermoBlowup.Dyn.Final.rc9_chart_part_a_family
#print axioms ThermoBlowup.Dyn.Final.rc9_dhG
-- FinalRegionalStrip: Theorem rc9:closure, (R4): the absorbing strip on every interior hot cut
#print axioms ThermoBlowup.Dyn.Final.C.hot_strip_trace_general
-- FinalRegional: Theorem rc9:closure: the conclusions (R1)–(R9)
#print axioms ThermoBlowup.Dyn.Final.C.hot_potential_chart
#print axioms ThermoBlowup.Dyn.Final.C.scaled_fuel_cap
#print axioms ThermoBlowup.Dyn.Final.C.rc9_regional_final
-- HotFuelWait: Remark hotfuelgradv5:wait: hot fuel gradients without an initial gradient bound
#print axioms ThermoBlowup.hot_fuel_gradient_wait
#print axioms ThermoBlowup.DynCold.hotfuel_chart_core_wait
#print axioms ThermoBlowup.DynCold.hotfuelgradv5_wait_chart
-- RemarkFacts: facts stated in the remarks of the paper
#print axioms ThermoBlowup.Remarks.not_integrableOn_of_asymptotic
#print axioms ThermoBlowup.Remarks.reaction_not_integrable
#print axioms ThermoBlowup.Remarks.localized_centroid_identity
#print axioms ThermoBlowup.Remarks.sum_min_one_rpow
#print axioms ThermoBlowup.Remarks.band_pattern
#print axioms ThermoBlowup.Remarks.band_derivatives
#print axioms ThermoBlowup.Remarks.band_pattern_moments
#print axioms ThermoBlowup.Remarks.filter_transient
#print axioms ThermoBlowup.Remarks.reference_state_phase_derivative
#print axioms ThermoBlowup.Remarks.constant_solutions_exceed
#print axioms ThermoBlowup.Remarks.constant_source_linear_growth
#print axioms ThermoBlowup.Remarks.burning_input_consequence
-- FinalTheoremA: Theorem A without hypotheses; rc9:main, evo:vanishing, ct20:intervals, sharpness
#print axioms ThermoBlowup.Dyn.Final.partVII_final
#print axioms ThermoBlowup.Dyn.Final.partVIIAll_final
#print axioms ThermoBlowup.Dyn.Final.paperResults_unconditional
#print axioms ThermoBlowup.Dyn.Final.theoremA_unconditional
#print axioms ThermoBlowup.Dyn.Final.rc9_main_unconditional
#print axioms ThermoBlowup.Dyn.Final.evo_vanishing_unconditional
#print axioms ThermoBlowup.Dyn.Final.sharpness_unconditional
#print axioms ThermoBlowup.Dyn.Final.intervals_unconditional
-- FinalMain: Theorem rc9:main in the form of the paper, with evo:origin, evo:terminal, ct20:intervals for the selected solution
#print axioms ThermoBlowup.Dyn.Final.shooting_family_full
#print axioms ThermoBlowup.Dyn.Final.chart_lam_sq_continuousOn
#print axioms ThermoBlowup.Dyn.Final.partVII_general
#print axioms ThermoBlowup.Dyn.Final.blowupSet_eq_zero
#print axioms ThermoBlowup.Dyn.Final.neumannIntervalsBlowup_of_solution
#print axioms ThermoBlowup.Dyn.Final.rc9_main_full
-- MainTheorems: entry point: theoremA, main_theorem, vanishing_rate with their axioms
#print axioms ThermoBlowup.theoremA
#print axioms ThermoBlowup.main_theorem
#print axioms ThermoBlowup.vanishing_rate
-- IntroFacts: facts stated in the introduction of the paper
#print axioms ThermoBlowup.Intro.heatKernel_le_sqrt_mul
#print axioms ThermoBlowup.Intro.temperature_bound_of_one_le
#print axioms ThermoBlowup.Intro.laplacian_coord
#print axioms ThermoBlowup.Intro.blowup_in_dimension
#print axioms ThermoBlowup.Intro.neumann_scaling
#print axioms ThermoBlowup.Intro.no_uniform_bound_on_unit_interval
-- DatumProfile: the reference profile as an initial datum: pocket, reaction layer, two-sided bounds of the hot fuel, scales
#print axioms ThermoBlowup.Dyn.DatumShape.pocket_fuel
#print axioms ThermoBlowup.Dyn.DatumShape.compare_halfline
#print axioms ThermoBlowup.Dyn.DatumShape.hot_fuel_lower
#print axioms ThermoBlowup.Dyn.DatumShape.dTheta_eq
#print axioms ThermoBlowup.Dyn.DatumShape.dTheta_pow
#print axioms ThermoBlowup.Dyn.DatumShape.dTheta_pos
#print axioms ThermoBlowup.Dyn.DatumShape.q_mul_dTheta
#print axioms ThermoBlowup.Dyn.DatumShape.q_eq
#print axioms ThermoBlowup.Dyn.DatumShape.dLam_eq
#print axioms ThermoBlowup.Dyn.DatumShape.ev_PlogP_le
#print axioms ThermoBlowup.Dyn.DatumShape.ev_P_scale
#print axioms ThermoBlowup.Dyn.DatumShape.hot_fuel_upper
#print axioms ThermoBlowup.Dyn.DatumShape.layer_fuel_upper
-- DatumPerturb: the perturbation z(α) and the phase h₀(α) are small compared with the profile
#print axioms ThermoBlowup.Dyn.DatumShape.ev_poly_delta
#print axioms ThermoBlowup.Dyn.DatumShape.familyZ_fuel_small
#print axioms ThermoBlowup.Dyn.DatumShape.refDepth_eq
#print axioms ThermoBlowup.Dyn.DatumShape.familyZ_temp_small
-- DatumShape: fuel and temperature in the selected datum
#print axioms ThermoBlowup.Dyn.DatumShape.datum_description
-- DatumPersist: the solution keeps the form of the datum in the chart
#print axioms ThermoBlowup.Dyn.DatumShape.classical_even
#print axioms ThermoBlowup.Dyn.DatumShape.state_form
#print axioms ThermoBlowup.Dyn.DatumShape.keepsForm_of_regional
-- RemainingTime: the time that remains until the blowup is λ²/2a to leading order (remark ct23:tangent (i))
#print axioms ThermoBlowup.Terminal.TChart.clock_ge
#print axioms ThermoBlowup.Terminal.TChart.speed_le_one
#print axioms ThermoBlowup.Terminal.TChart.remaining_time_L
#print axioms ThermoBlowup.Terminal.remaining_time
-- RemarkFacts2: further facts stated in the remarks of the paper
#print axioms ThermoBlowup.Remarks.kummer_rate_contribution
#print axioms ThermoBlowup.Remarks.tail_norm_choice
#print axioms ThermoBlowup.Remarks.reaction_size_hot_interval
#print axioms ThermoBlowup.Remarks.hot_slope_in_inner_variable
#print axioms ThermoBlowup.Remarks.pairing_normalization_identity
#print axioms ThermoBlowup.Remarks.column_derivative_identity
#print axioms ThermoBlowup.Remarks.geometric_forcing_identity
#print axioms ThermoBlowup.Remarks.frozen_geometric_output
#print axioms ThermoBlowup.Remarks.frozen_response_bound
#print axioms ThermoBlowup.Remarks.paired_forcing_bound
#print axioms ThermoBlowup.Remarks.base_chart_field_zero
#print axioms ThermoBlowup.Remarks.family_datum_split
#print axioms ThermoBlowup.Remarks.amplitude_column_tangent
#print axioms ThermoBlowup.Remarks.amplitude_relative_change
#print axioms ThermoBlowup.Remarks.amplitude_relative_constant
#print axioms ThermoBlowup.Remarks.amplitude_rate
-- FrameRate: the rate of the two frame eigenvalues and the bounded frame factors
#print axioms ThermoBlowup.FrameRate.hasDerivAt_bInt
#print axioms ThermoBlowup.FrameRate.continuous_bInt
#print axioms ThermoBlowup.FrameRate.bInt_eq_zero
#print axioms ThermoBlowup.FrameRate.abs_bInt_le
#print axioms ThermoBlowup.FrameRate.polyBdd_of_vanish
#print axioms ThermoBlowup.FrameRate.hasDerivAt_cutArg
#print axioms ThermoBlowup.FrameRate.hasDerivAt_cut
#print axioms ThermoBlowup.FrameRate.hasDerivAt_cut1
#print axioms ThermoBlowup.FrameRate.cut_left
#print axioms ThermoBlowup.FrameRate.cut_right
#print axioms ThermoBlowup.FrameRate.cut_bounds
#print axioms ThermoBlowup.FrameRate.continuous_cut
#print axioms ThermoBlowup.FrameRate.continuous_cut1
#print axioms ThermoBlowup.FrameRate.norm_le_of_vanish
#print axioms ThermoBlowup.FrameRate.le_norm_of_large
#print axioms ThermoBlowup.FrameRate.ColdProf.contf
#print axioms ThermoBlowup.FrameRate.ColdProf.contf'
#print axioms ThermoBlowup.FrameRate.ColdProf.contw
#print axioms ThermoBlowup.FrameRate.ColdProf.contw'
#print axioms ThermoBlowup.FrameRate.ColdProf.ha0
#print axioms ThermoBlowup.FrameRate.ColdProf.hν0
#print axioms ThermoBlowup.FrameRate.ColdProf.expν
#print axioms ThermoBlowup.FrameRate.ColdProf.eta_bound
#print axioms ThermoBlowup.FrameRate.ColdProf.expAB
#print axioms ThermoBlowup.FrameRate.ColdProf.react_le
#print axioms ThermoBlowup.FrameRate.ColdProf.small_exp
#print axioms ThermoBlowup.FrameRate.ColdProf.burn_le
#print axioms ThermoBlowup.FrameRate.ColdProf.fprime_le
#print axioms ThermoBlowup.FrameRate.ColdProf.wprime_ge
#print axioms ThermoBlowup.FrameRate.ColdProf.gauss_edge
#print axioms ThermoBlowup.FrameRate.ColdProf.reactd_le
#print axioms ThermoBlowup.FrameRate.ColdProf.Ederiv_le
#print axioms ThermoBlowup.FrameRate.coupledOp_approx
#print axioms ThermoBlowup.FrameRate.bInt_C2
#print axioms ThermoBlowup.FrameRate.bInt_nonneg
#print axioms ThermoBlowup.FrameRate.ColdProf.exp_le_G
#print axioms ThermoBlowup.FrameRate.ColdProf.small_coeff
#print axioms ThermoBlowup.FrameRate.ColdProf.cut_edge
#print axioms ThermoBlowup.FrameRate.abs_five
#print axioms ThermoBlowup.FrameRate.trial_one
#print axioms ThermoBlowup.FrameRate.continuous_quinticStep''
#print axioms ThermoBlowup.FrameRate.continuous_cut2
#print axioms ThermoBlowup.FrameRate.exists_mean
#print axioms ThermoBlowup.FrameRate.integrableOn_mom4
#print axioms ThermoBlowup.FrameRate.tail_norm
#print axioms ThermoBlowup.FrameRate.trial_two
#print axioms ThermoBlowup.FrameRate.approx_eigen_rate
#print axioms ThermoBlowup.FrameRate.poly_le_exp
#print axioms ThermoBlowup.FrameRate.cold_prof_family
#print axioms ThermoBlowup.FrameRate.rate_arith
#print axioms ThermoBlowup.FrameRate.trials_real
#print axioms ThermoBlowup.FrameRate.rate_at
#print axioms ThermoBlowup.FrameRate.frame_rate_family
#print axioms ThermoBlowup.FrameRate.poly_le_scale
#print axioms ThermoBlowup.FrameRate.frame_factors_bounded
-- RunningText: statements of the running text between the numbered results
#print axioms ThermoBlowup.RunningText.hasDerivAt_of_param
#print axioms ThermoBlowup.RunningText.time_to_blowup
#print axioms ThermoBlowup.RunningText.hasDerivAt_clock
#print axioms ThermoBlowup.RunningText.endpoint_time_factor
#print axioms ThermoBlowup.RunningText.inner_slope_facts
#print axioms ThermoBlowup.RunningText.strip_scale
#print axioms ThermoBlowup.RunningText.strips_of_comparable_scales
#print axioms ThermoBlowup.RunningText.strips_in_both_scales
#print axioms ThermoBlowup.RunningText.cutPoint_strictAnti
#print axioms ThermoBlowup.RunningText.two_cuts_needed
-- ColumnNorms: equation rc9:Dchi, the Gaussian norms of the dilated remainders
#print axioms ThermoBlowup.ColumnNorms.mom10_nonneg
#print axioms ThermoBlowup.ColumnNorms.integrableOn_mom10
#print axioms ThermoBlowup.ColumnNorms.gauss_edge
#print axioms ThermoBlowup.ColumnNorms.dil_norm_of_summary
#print axioms ThermoBlowup.ColumnNorms.strip_or_hot
#print axioms ThermoBlowup.ColumnNorms.cut_mem
#print axioms ThermoBlowup.ColumnNorms.rc9_Dchi_final
-- StatedForms: Lemma htail:asymptotics, Lemma rc9:fuelid and Corollary directv4:cor:239 in the form of the paper
#print axioms ThermoBlowup.Stated.rc9_fuelid
#print axioms ThermoBlowup.Stated.bound_of_isBigO
#print axioms ThermoBlowup.Stated.htail_asymptotics_stated
#print axioms ThermoBlowup.Stated.rc9_fuelid_family
#print axioms ThermoBlowup.Stated.directv4_cor239_family
-- StatedForms2: coldv3:asymptotics, coldv3:matching, directv4:lem:adj and extcutv4:tails, each in one theorem
#print axioms ThermoBlowup.Stated.coldv3_asymptotics_stated
#print axioms ThermoBlowup.Stated.coldv3_matching_stated
#print axioms ThermoBlowup.Stated.directv4_lem_adj_family
#print axioms ThermoBlowup.Stated.asmP_ge
#print axioms ThermoBlowup.Stated.extcutv4_tails_family
-- StatedForms3: Lemma thresholdv4:lemma in one theorem
#print axioms ThermoBlowup.Stated.threshold_parts
#print axioms ThermoBlowup.Stated.norm_sq_of_parts
#print axioms ThermoBlowup.Stated.thresholdv4_lemma_stated
-- StatedForms4: Lemma ampoverlapv4:lemma in one theorem
#print axioms ThermoBlowup.Stated.ampoverlapv4_lemma_family
-- OuterStated: Theorem outv4:theorem, Corollary outv4:scale and Lemma sectorcoupledv4:outer in the form of the paper
#print axioms ThermoBlowup.OuterStated.Dec.sub_mul
#print axioms ThermoBlowup.OuterStated.Dec.flux
#print axioms ThermoBlowup.OuterStated.zero_of_mono
#print axioms ThermoBlowup.OuterStated.eq_zero_of_flux
#print axioms ThermoBlowup.OuterStated.pow_le_exp
#print axioms ThermoBlowup.OuterStated.dec_of_poly
#print axioms ThermoBlowup.OuterStated.dec_of_recessive
#print axioms ThermoBlowup.OuterStated.poly_branch_eq
#print axioms ThermoBlowup.OuterStated.outv4_theorem_stated
#print axioms ThermoBlowup.OuterStated.sectorcoupledv4_outer_stated
#print axioms ThermoBlowup.OuterStated.recessive_identify
#print axioms ThermoBlowup.OuterStated.outv4_scale_stated
-- HotValueStated: Theorem hottempv5:theorem for the chart of the physical solution
#print axioms ThermoBlowup.HotValueStated.crossing_lawQB
#print axioms ThermoBlowup.HotValueStated.crossing_of_fuelinput
#print axioms ThermoBlowup.HotValueStated.hottempv5_theorem_chart
-- KernelIdentRows: the kernel function of an operator on `L²(m)` from its row and column representers
#print axioms ThermoBlowup.KernelId.RowCol.avg_le
#print axioms ThermoBlowup.KernelId.RowCol.aesm_avg
#print axioms ThermoBlowup.KernelId.RowCol.tendsto_avg
#print axioms ThermoBlowup.KernelId.RowCol.aesm_row
#print axioms ThermoBlowup.KernelId.RowCol.aesm_sqrtm
#print axioms ThermoBlowup.KernelId.RowCol.repr_of_integrable
#print axioms ThermoBlowup.KernelId.RowCol.trunc_ae
#print axioms ThermoBlowup.KernelId.RowCol.trunc_integrable
#print axioms ThermoBlowup.KernelId.RowCol.row_ae_eq
#print axioms ThermoBlowup.KernelId.RowCol.row_norm_sq_ae
#print axioms ThermoBlowup.KernelId.RowCol.col_norm_sq_ae
#print axioms ThermoBlowup.KernelId.RowCol.norm_sq_transfer
#print axioms ThermoBlowup.KernelId.RowCol.main
-- KernelStated: Lemma greenV4:scalar, Corollary greenV4:bracket, Lemma lowv4:kernels and Lemma pocketv4:kernels for the kernel functions themselves
#print axioms ThermoBlowup.KernelId.exists_kernel_core
#print axioms ThermoBlowup.KernelId.exists_kernel
#print axioms ThermoBlowup.KernelId.adjoint_mem_of_inverse
#print axioms ThermoBlowup.KernelId.rpow_aux4
#print axioms ThermoBlowup.KernelId.rpow_aux8
#print axioms ThermoBlowup.KernelId.le_of_fourth
#print axioms ThermoBlowup.KernelId.le_of_eighth
#print axioms ThermoBlowup.KernelId.bracket_facts
#print axioms ThermoBlowup.KernelId.IsConjKernel.phys
#print axioms ThermoBlowup.KernelId.green_scalar_core
#print axioms ThermoBlowup.KernelId.greenV4_scalar_stated
#print axioms ThermoBlowup.KernelId.rpow_half_inv
#print axioms ThermoBlowup.KernelId.rpow_three_half_inv
#print axioms ThermoBlowup.KernelId.greenV4_bracket_stated
#print axioms ThermoBlowup.KernelId.sqrt_aux1
#print axioms ThermoBlowup.KernelId.sqrt_aux2
#print axioms ThermoBlowup.KernelId.sqrt_aux3
#print axioms ThermoBlowup.KernelId.pocketv4_kernels_stated
#print axioms ThermoBlowup.KernelId.lowv4_kernels_stated
-- FuelEigenList: Theorem fuelv4:theorem with the eigenvalues numbered from zero
#print axioms ThermoBlowup.exists_isGreatest_of_finite_Ici
#print axioms ThermoBlowup.exists_strictAnti_range
#print axioms ThermoBlowup.FuelHyp.eigs_finite_Ici
#print axioms ThermoBlowup.FuelHyp.eigs_infinite
#print axioms ThermoBlowup.FuelHyp.exists_eigen_list
#print axioms ThermoBlowup.FuelV4Conclusions.eigenList
#print axioms ThermoBlowup.fuelv4_theorem_stated
-- FinalHeadlines: the results of Part VII for the final family with nothing assumed except the data, the cuts and the window for `ν`
#print axioms ThermoBlowup.Dyn.Final.fimiv7_identification_headline
#print axioms ThermoBlowup.Dyn.Final.fimiv7_residues_headline
#print axioms ThermoBlowup.Dyn.Final.uc8_rawobs_headline
#print axioms ThermoBlowup.Dyn.Final.fimiv7_allpairinterface_headline
#print axioms ThermoBlowup.Dyn.Final.ct17_causal_headline
#print axioms ThermoBlowup.Dyn.Final.rc9_admissible_of_columns
#print axioms ThermoBlowup.Dyn.Final.rc9_admissible_headline
#print axioms ThermoBlowup.Dyn.Final.rc9_chart_headline
#print axioms ThermoBlowup.Dyn.Final.rc9_initialstate_headline
#print axioms ThermoBlowup.Dyn.Final.rc9_closure_headline
#print axioms ThermoBlowup.Dyn.Final.rc9_tubeimplies_headline
#print axioms ThermoBlowup.Dyn.Final.uc8_ambient_improved_headline
#print axioms ThermoBlowup.Dyn.Final.rc9_regional_headline
#print axioms ThermoBlowup.Dyn.Final.tube_strip_headline
#print axioms ThermoBlowup.Dyn.Final.rc9_chart_part_a_headline
#print axioms ThermoBlowup.Dyn.Final.initial_tube_headline
-- HotChartForms: Lemmas `hotstripv5:absorption` and `hottempgradv5:forcing` for the chart of the physical solution
#print axioms ThermoBlowup.DynCold.strip_E_lower
#print axioms ThermoBlowup.DynCold.hotstripv5_absorption_chart
#print axioms ThermoBlowup.DynCold.hottempgradv5_forcing_chart
-- ChartSlow: the slow quantities of a chart trajectory at one time, and the passage of a bound between moving cuts to the last time
#print axioms ThermoBlowup.DynCold.SlowAt.β0
#print axioms ThermoBlowup.DynCold.SlowAt.P8
#print axioms ThermoBlowup.DynCold.SlowAt.P0
#print axioms ThermoBlowup.DynCold.SlowAt.Pβ
#print axioms ThermoBlowup.DynCold.SlowAt.a5
#print axioms ThermoBlowup.DynCold.SlowAt.B0
#print axioms ThermoBlowup.DynCold.SlowAt.a2P
#print axioms ThermoBlowup.DynCold.SlowAt.aeff_le
#print axioms ThermoBlowup.DynCold.chart_slowAt
#print axioms ThermoBlowup.DynCold.cutPoint_mono
#print axioms ThermoBlowup.DynCold.strip_right_endpoint
-- HotStripChart: Theorem `hotstripv5:comparison` and Corollaries `hotstripv5:smalltrace`, `hotstripv5:referenceinitial` for the chart of the physical solution
#print axioms ThermoBlowup.DynCold.strip_inputs_chart
#print axioms ThermoBlowup.DynCold.edgeBar_continuousOn
#print axioms ThermoBlowup.DynCold.hotstripv5_comparison_chart
#print axioms ThermoBlowup.DynCold.edgeBar_nonneg
#print axioms ThermoBlowup.DynCold.hotstripv5_smalltrace_chart
#print axioms ThermoBlowup.DynCold.hotstripv5_referenceinitial_chart
-- HotFuelMatChart: Lemma `hotfuelv5:material` for the chart of the physical solution, and the reference temperature beyond the hot cut
#print axioms ThermoBlowup.DynCold.hot_point_facts
#print axioms ThermoBlowup.DynCold.chartFuelBar_eq_hotBar
#print axioms ThermoBlowup.DynCold.hotfuelv5_material_chart
-- HotFuelThmChart: Theorem `hotfuelv5:theorem` and Corollary `hotfuelv5:reaction` for the chart of the physical solution
#print axioms ThermoBlowup.Dyn.Final.C.hotfuelv5_reaction_chart
-- HotFlatChart: Theorem `hotflatv5:theorem` and Corollary `hotflatv5:comparison` for the chart of the physical solution
#print axioms ThermoBlowup.Dyn.Final.C.hotflatv5_comparison_chart
#print axioms ThermoBlowup.Dyn.Final.C.hotflatv5_theorem_chart
-- HotCylinderChart: Lemma `hotfuelgradv5:cylinders` for the chart of the physical solution
#print axioms ThermoBlowup.DynCold.hot_fuel_chartW
#print axioms ThermoBlowup.DynCold.chartFuelBar_pos
#print axioms ThermoBlowup.DynCold.hotfuelgradv5_cylinders_chart
-- GeneralForms: Lemma `uc8:strip` (a) for bounded coefficients and Lemma `rc9:apriori` for absolutely continuous functions
#print axioms ThermoBlowup.uc8_strip_a_stated
#print axioms ThermoBlowup.rc9_apriori_stated
