"""Keep VM29 coverage claims independent of inventory surface updates.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import hashlib
import json


# Preserve the existing text in coverage.json. Each key binds an individual
# row to its own fields. The coverage checker also derives boundary statuses
# and checks its route-specific proof constants independently.
FIELDS = {
    'groups': ('status', 'blocker'),
    'boundaries': ('status', 'blocker'),
    'paths': ('proof_scope', 'gaps'),
}


def claim_digests(data):
    """Hash exact strings by field name. Ignore the storage order of rows."""
    records = {'classification_scope': data.get('classification_scope')}
    for section, fields in FIELDS.items():
        for row in data[section]:
            key = f"{section}:{row['id']}"
            if key in records:
                raise ValueError('duplicate VM29 claim: ' + key)
            records[key] = {field: row.get(field) for field in fields}
    return {key: hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
            for key, value in records.items()}


def check_claims(data):
    observed = claim_digests(data)
    changed = [key for key in sorted(observed.keys() | CLAIMS.keys()) if observed.get(key) != CLAIMS.get(key)]
    if changed:
        raise ValueError('unreviewed VM29 coverage claims: ' + ', '.join(changed))


# Compare each changed claim with its scope and evidence before changing
# the corresponding entry here. Surface rebinds cannot refresh this table.
CLAIMS = {
    'boundaries:coefficient-paradigm': '2808a06e2364caac84868dee03fb7de19be3311418c823be282ccd08303b56b5',
    'boundaries:contract': 'a68e2ad7b5e97a3984292d56344926082cf750cd944970e579d7331b159c6e4b',
    'boundaries:engineering-instrument': 'e49ba4c860dc1d808094423f8588c6156b4ad555cce47dab6210e2a68978abae',
    'boundaries:engineering-openqasm': '527c4f79ecac9a01bf7fc1eb7dc261c47bf58f2d892b4fa898c66edc1c251667',
    'boundaries:engineering-openqasm-gate': 'f122cb3a2336a307ee4d111b54e2cf6ff28aab80f5acad6361e61e03c0705b26',
    'boundaries:engineering-pure': 'b2d4db8235369dd41b79d48e282cdb052b2ade04f12fb8499952a7ca0ef5fbd0',
    'boundaries:engineering-pure-tensor': '96bc12a2f1b8b110f844c33ee7be6ef40006d39c790556adf48648a32d4d468f',
    'boundaries:execution': 'fae1aa564971c37ab7f08f03c3608d43bfb1373020d9632d9991d816126a207c',
    'boundaries:finite-carrier': '632349a3209d51695dedd4d1fbcee0a368dee9dc1f9dcf705a1a1f82f22cf0be',
    'boundaries:finite-leaf': 'a68e2ad7b5e97a3984292d56344926082cf750cd944970e579d7331b159c6e4b',
    'boundaries:foreign': 'a68e2ad7b5e97a3984292d56344926082cf750cd944970e579d7331b159c6e4b',
    'boundaries:function': 'a68e2ad7b5e97a3984292d56344926082cf750cd944970e579d7331b159c6e4b',
    'boundaries:hierarchy-coefficient': '24f6c8ee70ef5e7b2a24e9b43a67f82269c0bf0bf8d6a55a13459d2a0c7415fa',
    'boundaries:hierarchy-execution': 'fae1aa564971c37ab7f08f03c3608d43bfb1373020d9632d9991d816126a207c',
    'boundaries:hierarchy-inspect': 'a68e2ad7b5e97a3984292d56344926082cf750cd944970e579d7331b159c6e4b',
    'boundaries:instrument-composition': 'fe6d437ae759998636cfbf50751b38c7402ad3c69b78f5fa61c6f4d3b8069c4b',
    'boundaries:lean-finite-component-v024': '3d36ce547e2bdab34c176455922848d2ef396fc5963e921aeb591b8dce2e0250',
    'boundaries:named-qpe-components': 'a68e2ad7b5e97a3984292d56344926082cf750cd944970e579d7331b159c6e4b',
    'boundaries:native-components': '3d36ce547e2bdab34c176455922848d2ef396fc5963e921aeb591b8dce2e0250',
    'boundaries:ordinary-result': 'dcffc5df716233373cc1916a2e97f2c47f375e886242221b50506c46340b8fb9',
    'boundaries:preparation-component': '3d36ce547e2bdab34c176455922848d2ef396fc5963e921aeb591b8dce2e0250',
    'boundaries:qirf': 'fe6d437ae759998636cfbf50751b38c7402ad3c69b78f5fa61c6f4d3b8069c4b',
    'boundaries:qirf-native-v028': 'fe6d437ae759998636cfbf50751b38c7402ad3c69b78f5fa61c6f4d3b8069c4b',
    'boundaries:qirf-native-v029': 'a68e2ad7b5e97a3984292d56344926082cf750cd944970e579d7331b159c6e4b',
    'boundaries:qmatch-component': '7316397bd598e8983b93d1d976358de7f3447848cd0d5f954c2c83b2f7680912',
    'boundaries:raw': 'a68e2ad7b5e97a3984292d56344926082cf750cd944970e579d7331b159c6e4b',
    'boundaries:readout-component': '3d36ce547e2bdab34c176455922848d2ef396fc5963e921aeb591b8dce2e0250',
    'boundaries:runtime-result': '53aceb519902e143349c8e46f2eddccb915c6705d9b22599f83ceb306be450eb',
    'boundaries:sized-source-proposal': 'a68e2ad7b5e97a3984292d56344926082cf750cd944970e579d7331b159c6e4b',
    'boundaries:source': '440bb517392cdbf7251c84acbfabfdd47160a6bd5b8fd294accec5f7cee83f12',
    'boundaries:source-edition-configuration': '2bbbf5f563c018a559cd1c5014cff4600245309482820280ae22dc27ad4216d4',
    'classification_scope': 'e24ddc139ffd2a5ca242a9cf68feddac75a4a3ffbe70b89c13fe2512bfe8e56f',
    'groups:analysis-observation': 'de5f60d60cf682c184e2286aea6017ed4e3177cadd64f683be1cee85e7fff4c1',
    'groups:coefficient-paradigm': '2808a06e2364caac84868dee03fb7de19be3311418c823be282ccd08303b56b5',
    'groups:engineering-instrument': 'e49ba4c860dc1d808094423f8588c6156b4ad555cce47dab6210e2a68978abae',
    'groups:engineering-openqasm': '527c4f79ecac9a01bf7fc1eb7dc261c47bf58f2d892b4fa898c66edc1c251667',
    'groups:engineering-openqasm-gate': 'f122cb3a2336a307ee4d111b54e2cf6ff28aab80f5acad6361e61e03c0705b26',
    'groups:engineering-pure': 'b2d4db8235369dd41b79d48e282cdb052b2ade04f12fb8499952a7ca0ef5fbd0',
    'groups:engineering-pure-tensor': '96bc12a2f1b8b110f844c33ee7be6ef40006d39c790556adf48648a32d4d468f',
    'groups:execution': 'cb5c5f50ab8bd05188520c449ab18f08005ce1d7b11b869b99963f42eb502173',
    'groups:execution-view-encoding': '7901d3c5de9a26c33d844413bd9a17c1745325ac8bb67d438d6c0ee2388547e9',
    'groups:finite-bits-interface': '095714a425ca072338c05ad264c1aace309a7dfe46d5d73482245a072e3fd98d',
    'groups:finite-carrier': '632349a3209d51695dedd4d1fbcee0a368dee9dc1f9dcf705a1a1f82f22cf0be',
    'groups:finite-contract': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'groups:finite-leaf': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'groups:finite-meaning': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'groups:foreign': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'groups:function-evidence': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'groups:hierarchical-execution': 'cb5c5f50ab8bd05188520c449ab18f08005ce1d7b11b869b99963f42eb502173',
    'groups:hierarchy': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'groups:hierarchy-coefficient': '24f6c8ee70ef5e7b2a24e9b43a67f82269c0bf0bf8d6a55a13459d2a0c7415fa',
    'groups:instrument': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:named-qpe-host': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'groups:ordinary-result': 'dcffc5df716233373cc1916a2e97f2c47f375e886242221b50506c46340b8fb9',
    'groups:preparation': 'f012b92535e4b7aa562a1877f123cd84e730002cf98a94ddb7a9aebc1129dff1',
    'groups:qmatch-component': '7316397bd598e8983b93d1d976358de7f3447848cd0d5f954c2c83b2f7680912',
    'groups:qraii-local-exit': '7453178a6ec25b58ea7bdd09fc0ac034327e1ef6bd3ab2dffd0a0b94617f3091',
    'groups:raw-ApplyUnitary': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-CertifiedCompute': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-ClassicalAnd': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-ClassicalBranch': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-ClassicalConst': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-ClassicalNot': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-ClassicalXor': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-Cnot': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-ComputeUseUncompute': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-Discard': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-Gate': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-Init0': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-Join': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-LiftBasis': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-MeasureZ': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-PackUnit': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-QuantumIf': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-Reset': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-Split': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-StructuralCompute': '2e34a101d3069e7bb2095b766d8a03806fc0a9520ecce59abee9197ad8748213',
    'groups:raw-Toffoli': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-UnpackUnit': '4b57b297fb80fe6df20ffc077988cc241e8cd7b932afe799b612fd95c2cafbdc',
    'groups:raw-core': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'groups:readout': 'f012b92535e4b7aa562a1877f123cd84e730002cf98a94ddb7a9aebc1129dff1',
    'groups:runtime-result': '53aceb519902e143349c8e46f2eddccb915c6705d9b22599f83ceb306be450eb',
    'groups:scalar': 'cb5c5f50ab8bd05188520c449ab18f08005ce1d7b11b869b99963f42eb502173',
    'groups:sized-source': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'groups:source': '89bd31e797d28d3e077ffe856b261cb30086223f5672b01e76ebd6dd544091d9',
    'groups:source-excl': 'd3742d654feb5eba2ae22878d044df5a6b9d6338d1887fe481cf03874c831a09',
    'groups:transport': '06c51cc73dec29551beb40047a1435e8ae4072f5332748b1a493053274e45002',
    'paths:carrier-check': 'b0d53ce0de5441444a6c03f6a5b21f441fada0d6bacd3b132443bec46cacd997',
    'paths:carrier-proposal': 'bee4bd0a7a0d7eb99f7bbfcc2e765bfcd621b4b31359af8aef6cbf3c6a88b3f0',
    'paths:carrier-views': '9ac27e00a599e4a9c19b6958dd6f1a22f24fd929b1c8c797fd8cf8eeb27ee209',
    'paths:checked-views': '306f0f958bcc2c9ec6fb6099249b139b839f4f315cab610ed5ad38389ab71801',
    'paths:coefficient-membership': '870c30c8beefe0c7ce502195f0789435da4dd2ce41b8f4e8ae3a4852679c0d1f',
    'paths:contract-acceptance': '302cbeac9a18720db02fe963583056fcc1d78ea6619d606d3baa2edf49345242',
    'paths:engineering-instrument-check': '079882b8d78a5464b5d348be92a7a0ac955881edff59846fd89f07f5ad30d308',
    'paths:engineering-openqasm-check': '281b6b90674d05c2137551fac3e4bc3207398ad3ca1039a73f4a80ec25dfc02f',
    'paths:engineering-openqasm-gate-check': 'e63c56c29268dc9c1a0c6b49b80bc6f1c56589c4d995f3a19672a82b735718e0',
    'paths:engineering-pure-check': 'bd6572836eb35459e12319264320716ca67ee70493ae1dc5d03eb92310fceb71',
    'paths:engineering-pure-tensor-check': 'c9258c993120263260a589b205a79b9c63963b8d435cda9d4c562e731c272466',
    'paths:finite-coefficient-selection': '7b1fbf556f7c6b2c60d1fada9414cd67afe0089aecd21da0b41bb7ae37a7e400',
    'paths:finite-component': 'ce7ca4f9aca956aa4a5ebf2ee9d308898a9f7986622c9a04057d5cdf6a405250',
    'paths:finite-proposal': '3f10503dadeb6a270fb733a63ecdf0f2df6785ae7fd8b8f23781239ce00bf88a',
    'paths:foreign-export': '1af057bb21a393d96a9783a6a4ed95a309f35c5aa8c77234e41ad981c268a140',
    'paths:hierarchy-coefficient-admission': '8da220b0c5ef4fe2bb84f15887475d24a95bd85a76e8de6c2e988da9f1204721',
    'paths:hierarchy-configuration': 'a1e2bf6d80a98345fcb06418c3cf953d3f1f81e4239fb93fdb744c11ce69f880',
    'paths:hierarchy-control': 'ed55bb8078affcbcb5c8540da16bebaa093fbe424216a0e8830742c9e252c3c8',
    'paths:hierarchy-equivalence': 'abcde938a570d7057328e81f769615caf6833397ec17b23e26a098a62592a66d',
    'paths:hierarchy-execution': '479c86105fc81ce9d7935938b2dd693dac141c6f3e0fec0272ece4a2b945b49a',
    'paths:hierarchy-fourier': 'eff80b0aa5d13cfb0d220ebacdb7ba22e8a13f796b1ddd9c2fffc9b13e55852a',
    'paths:hierarchy-inspect': 'fe2fa7b14f150470917794bd661a68adab2d04160b666bfe34494bb33a1cda79',
    'paths:hierarchy-instrument': '73f6780add56ff0d21775f3ef778596cd5885cee9a2aca1cd23109fd34927968',
    'paths:hierarchy-openqasm-realization': 'e34f236e343c3064da8dec27f67801af77aaf12c94fa016d568126581c284f47',
    'paths:hierarchy-qpe': 'b14a342be4edd122926806fa67a118cc8abfc5dac2df228398c87ec87dc520b3',
    'paths:hierarchy-request': 'd984011882cc23227a5961dc96a59de1eeb9e9c02f116c7c9fb5e94b48f89f26',
    'paths:host-execution': '5ef61ba6596b2fc7c529018006bd68eaded64aba60b05cebca20736f643f0f67',
    'paths:openqasm-placement': '319804139f910fd9d318d8afa93e34110f1f5d26f81ef24f78ab2587d049e690',
    'paths:ordinary-acceptance': '841b3888c7c004e31420e13f425e2a119e6d8b06f176cf6fc1a264bada80e894',
    'paths:ordinary-result-check': '83e7d6744f6d25fd5c517e62a9b0a7b119e8c9744459c2b1e5f44d0fe2709b6f',
    'paths:ordinary-result-proposal': '3f63f628fe50e6dcf89f20ee79107ea159801f89bc0d3c9a219986b550a14b9a',
    'paths:ordinary-result-views': 'aac1e03977afc86ceced770cbf84e20fb484de5599321fc8c6ceaa4cf9440708',
    'paths:phase-components': '26b99b4cce6f6bed10b03b4f1fea5f13cde9baa5e7622738e2643dcf0ade0b90',
    'paths:phase-computation': 'edfabc285fd2eaf8b2e1037c1b2c77c7ca024656bc57a0cc9c970e892905f649',
    'paths:preparation-component': '53285c86b6ece482e64bc5c242eb4262e2f324440ba01b2cf8ba72befb0c6e8e',
    'paths:qmatch-check': 'baf3ca7540aca1fd81bcc97ed84fbb588e7fc72183b9b80111f36152fefc7110',
    'paths:qmatch-proposal': '82ccdba294a9736dadf59b7feef67eea9423021805cd29c023644d3bda04785d',
    'paths:qmatch-v5-check': '346642b5a7daa2c1f8a2809085d3393adb5260332b91d01189a1f65e8769aeb4',
    'paths:qmatch-views': 'ca4836d7609d56751313e75f3d566e1384225d01eff271eaa52961ee2bbbdc1a',
    'paths:raw-proposal': '06a0fdb6cf8d62d0367fc773aa2e731d626e17d072327a1dfdf45eaa56e54d39',
    'paths:readout-component': '8e6bf8e88c0be124d1bd30aa51d9d07723dc6c27d316066d6bc2bf5e503339ee',
    'paths:rinf-control-wide': '928e933db65766b4dd39c673de5d0ff058d55ac6bc204bc4bc3f6e433cbd63f4',
    'paths:rinf-membership-wide': '1ec90371d962a8a9efb809131a1f8cc5cd41b0307766422b1dd7b066c6d67478',
    'paths:runtime-result-check': '30a21f96e37ca5598ef391119f083e2cebbb4d20dd35b1b62de2aef7b578ed6b',
    'paths:runtime-result-proposal': 'c40198433be51b51eb421646f566b19a1dc41a433ea429137428c0c010654532',
    'paths:runtime-result-views': 'c40198433be51b51eb421646f566b19a1dc41a433ea429137428c0c010654532',
    'paths:sized-proposal': '5390a746d718f8db79510f51c67d875d94abdd37e879ea810342de3db35beff1',
    'paths:source-carrier-check': 'b0d53ce0de5441444a6c03f6a5b21f441fada0d6bacd3b132443bec46cacd997',
    'paths:source-configuration': 'e1a2956aa13161574997276427b9bf0a13923d050fe25df0c48291fc2898d647',
    'paths:source-documentation': '578374077568b76a2aea0b2ec466de64ec4d99ab353045d8e7c31237b43b8439',
    'paths:source-meaning-check': '854b086e303d83718db202b5d348a6a1f248706ff3a2acc1c67074a3313ebf02',
}
