import { defineConfig } from 'astro/config';
import starlight from '@astrojs/starlight';
import remarkMath from 'remark-math';
import rehypeKatex from 'rehype-katex';
import guides from './guides.json' with { type: 'json' };
import navigation from './navigation.json' with { type: 'json' };

export default defineConfig({
  site: 'https://peigongdsd.github.io',
  base: '/gate',
  markdown: {
    remarkPlugins: [remarkMath],
    rehypePlugins: [rehypeKatex],
  },
  integrations: [starlight({
    title: 'Gate',
    logo: { light: './src/assets/gate-light.svg', dark: './src/assets/gate-dark.svg' },
    expressiveCode: { defaultProps: { wrap: true } },
    customCss: ['katex/dist/katex.min.css', './src/theme.css'],
    social: [{ icon: 'github', label: 'GitHub', href: 'https://github.com/peigongdsd/gate' }],
    sidebar: [
      { label: 'Overview', items: [
        { slug: '', label: 'Introduction' }, 'overview/architecture',
        'overview/installation', 'overview/compatibility',
      ] },
      { label: 'Guides', items: guides },
      { label: 'Configuration', items: navigation },
      { label: 'Concepts', items: [
        'concepts/request-lifecycle',
        'concepts/routing',
        'concepts/transports',
        'concepts/tls',
        { label: 'Identity-aware proxy', items: [
          'concepts/iap/authentication-and-authorization',
          'concepts/iap/oidc-providers',
          'concepts/iap/scopes-and-claims',
          'concepts/iap/authorization-expressions',
          'concepts/iap/sessions',
          'concepts/iap/shared-callbacks',
          'concepts/iap/forward-auth',
        ] },
        'concepts/signed-links',
      ] },
      { label: 'Operations', items: [
        'operations/deployment',
        'operations/cli',
        'operations/logging',
        'operations/timeouts',
        'operations/certificates',
        'operations/secrets-and-state',
        'operations/security',
        'operations/troubleshooting',
      ] },
      { label: 'Internals', items: [
        'internals/architecture',
        'internals/compilation',
        'internals/verification',
        { label: 'Routing compiler', items: [
          'internals/routing-compiler/route-selection',
          'internals/routing-compiler/tdfa-specification',
          'internals/routing-compiler/optimizations',
        ] },
        'internals/concurrency',
        'internals/listener-lifecycle',
        'internals/http3',
        'internals/identity-storage',
        'internals/performance',
      ] },
      { label: 'Contributing', items: [
        'contributing/development-environment',
        'contributing/testing',
        'contributing/benchmarking',
        'contributing/documentation',
        'contributing/release-process',
      ] },
    ],
  })],
});
